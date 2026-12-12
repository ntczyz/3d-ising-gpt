import Tile148

namespace ConeProduct148
open Tile148 Finset
open scoped BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

-- All stages use the final site's configuration space. An inactive spin
-- has one-site parameter 1, exactly an identity link, not an extra bond.
abbrev Layer (I : Type*) := Finset I × Finset (I × I)
abbrev Mat (I : Type*) := Matrix (Config I) (Config I) ℝ

theorem inactive (x y : Bool) : edge 1 x y = if x=y then 1 else 0 := by
  cases x <;> cases y <;> norm_num [edge,spin]

def masked (t : ℝ) (A : Finset I) (i : I) := if i ∈ A then t else 1
def links (t : ℝ) (A : Finset I) : Mat I :=
  Matrix.of fun x y => ∏ i, edge (masked t A i) (x i) (y i)

theorem mask_ne {t : ℝ} (h : t ≠ 0) (A : Finset I) (i : I) :
    masked t A i ≠ 0 := by unfold masked; split <;> simp [h]

theorem mask_inv (t : ℝ) (A : Finset I) (i : I) :
    masked t⁻¹ A i = (masked t A i)⁻¹ := by by_cases h : i ∈ A <;> simp [masked,h]

theorem symmetry (t : ℝ) (A : Finset I) : (links t A)ᵀ = links t A := by
  ext x y
  simp only [Matrix.transpose_apply,links, Matrix.of_apply]
  apply prod_congr rfl
  intro i _
  unfold edge
  ring

theorem reverse_vertical (t : ℝ) (ht : t ≠ 0) (A : Finset I) :
    links t⁻¹ A * links t A = 1 := by
  ext x z
  simp only [Matrix.mul_apply,links,Matrix.of_apply,Matrix.one_apply,← prod_mul_distrib,mask_inv]
  have h := prod_univ_sum (fun _ : I => (univ : Finset Bool))
    (fun i y => edge (masked t A i)⁻¹ (x i) y * edge (masked t A i) y (z i))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp_rw [edge_sum _ (mask_ne ht _ _)]
  by_cases he : x=z
  · subst z; simp
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem vertical (b : Config I) (t : ℝ) (ht : t ≠ 0) (A : Finset I) :
    links t⁻¹ A * U b = (t⁻¹ ^ A.card) • (U b * links t A) := by
  have h : ∏ i, (masked t A i)⁻¹ = t⁻¹ ^ A.card := by
    simp only [← mask_inv, masked, ← prod_filter]
    simp
  ext x y
  rw [right_U, Matrix.smul_apply, smul_eq_mul,left_U,← h]
  simp only [links,Matrix.of_apply,parity, ← prod_mul_distrib,mask_inv]
  apply prod_congr rfl
  intro i _
  exact one_site _ (mask_ne ht A i) (b i) (x i) (y i)

def L (t q : ℝ) (a : Layer I) := links t a.1 * Matrix.diagonal (boltzmann q a.2)
def B (t q : ℝ) (a : Layer I) :=
  Matrix.diagonal (fun x => (boltzmann q a.2 x)⁻¹) * links t⁻¹ a.1

theorem inverse (t q : ℝ) (ht : t ≠ 0) (hq : q ≠ 0) (a : Layer I) :
    B t q a * L t q a = 1 := by
  rw [B,L,mul_assoc,← mul_assoc (links t⁻¹ _),reverse_vertical t ht,one_mul,
    Matrix.diagonal_mul_diagonal]
  ext x y
  simp [Matrix.diagonal_apply,Matrix.one_apply,boltzmann_ne q hq]

def good (b : Config I) (a : Layer I) := ∀ e ∈ a.2, b e.1 ≠ b e.2

theorem step (t q : ℝ) (b : Config I) (ht : t ≠ 0) (a : Layer I) (ha : good b a) :
    B t q a * U b = (t⁻¹ ^ a.1.card) • (U b * (L t q a)ᵀ) := by
  rw [B, L, mul_assoc, vertical b t ht, Matrix.mul_smul, ← mul_assoc,
    D_intertwine b _ (boltzmann_flip q b a.2 ha),Matrix.transpose_mul,
    Matrix.diagonal_transpose,symmetry,mul_assoc]

def forward (t q : ℝ) : List (Layer I) → Mat I
  | [] => 1
  | a::as => L t q a * forward t q as
def backward (t q : ℝ) : List (Layer I) → Mat I
  | [] => 1
  | a::as => backward t q as * B t q a
def volume : List (Layer I) → ℕ
  | [] => 0
  | a::as => a.1.card + volume as

theorem undo (t q : ℝ) (ht : t ≠ 0) (hq : q ≠ 0) (ls : List (Layer I)) :
    backward t q ls * forward t q ls = 1 := by
  induction ls with
  | nil => simp [backward,forward]
  | cons a ls ih =>
    rw [backward,forward,mul_assoc,← mul_assoc (B t q a),inverse t q ht hq, one_mul,ih]

theorem all_steps (t q : ℝ) (b : Config I) (ht : t ≠ 0) (ls : List (Layer I))
    (ok : ∀ a ∈ ls, good b a) :
    backward t q ls * U b = (t⁻¹ ^ volume ls) • (U b * (forward t q ls)ᵀ) := by
  induction ls with
  | nil => simp [backward,forward,volume]
  | cons a ls ih =>
    rw [backward, forward,volume, mul_assoc,step t q b ht a (ok a (by simp)),
      Matrix.mul_smul,← mul_assoc, ih (fun c hc => ok c (by simp [hc])),
      Matrix.smul_mul,smul_smul,pow_add,Matrix.transpose_mul,mul_assoc]

theorem cone (t q : ℝ) (b : Config I) (ht : 0<t) (ls : List (Layer I))
    (ok : ∀ a ∈ ls, good b a) :
    t⁻¹ ^ volume ls * (mass (forward t q ls))^2 ≤
      (2^(Fintype.card I) : ℝ)^3 *
      (Matrix.trace ((U b)ᵀ * (backward t q ls * U b) * forward t q ls) /
        (2^(Fintype.card I) : ℝ)) := by
  rw [all_steps t q b ht.ne' ls ok, Matrix.mul_smul, ← mul_assoc (U b)ᵀ,
      U_orthogonal,one_mul,Matrix.smul_mul]
  exact actual_normalized _ _ (pow_nonneg (inv_nonneg.mpr ht.le) _)

#print axioms inactive
#print axioms reverse_vertical
#print axioms step
#print axioms undo
#print axioms all_steps
#print axioms cone
end
end ConeProduct148
