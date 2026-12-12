import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped BigOperators Matrix
namespace Tile148

section Gram
variable {I : Type*} [Fintype I] [DecidableEq I]

def mass (X : Matrix I I ℝ) := ∑ i, ∑ j, X i j

theorem gram_trace (X : Matrix I I ℝ) :
    Matrix.trace (Xᵀ * X) = ∑ i, ∑ j, (X i j)^2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

theorem mass_lower (X : Matrix I I ℝ) :
    mass X ^ 2 ≤ (Fintype.card I : ℝ)^2 * Matrix.trace (Xᵀ * X) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I × I => (1 : ℝ))
    (fun ij => X ij.1 ij.2)
  simpa [gram_trace, mass, Fintype.sum_prod_type, sq, Finset.mul_sum] using h

theorem normalized_lower (X : Matrix I I ℝ) (c : ℝ) (hc : 0 ≤ c) :
    c * mass X ^ 2 ≤ (Fintype.card I : ℝ)^2 * Matrix.trace (c • (Xᵀ * X)) := by
  rw [Matrix.trace_smul, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mass_lower X) hc

theorem gram_step (X M : Matrix I I ℝ) :
    Mᵀ * (Xᵀ * X) * M = (X*M)ᵀ * (X*M) := by
  rw [Matrix.transpose_mul]
  simp only [mul_assoc]

theorem iterate {B U M : Matrix I I ℝ} {c : ℝ}
    (h : B*U = c • (U*Mᵀ)) (k : ℕ) :
    B^k * U = c^k • (U * (Mᵀ)^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, h, Matrix.mul_smul, ← mul_assoc, ih,
      Matrix.smul_mul, smul_smul, pow_succ, mul_comm c (c^k), pow_succ, mul_assoc]

theorem tile_return {B U M : Matrix I I ℝ} {c : ℝ}
    (hu : Uᵀ * U = 1) (h : B*U = c • (U*Mᵀ)) (k : ℕ) :
    Uᵀ * B^k * U * M^k = c^k • ((M^k)ᵀ * M^k) := by
  rw [mul_assoc Uᵀ, iterate h, Matrix.mul_smul, ← mul_assoc, hu, one_mul,
      Matrix.smul_mul, Matrix.transpose_pow]
end Gram

abbrev Config (I : Type*) := I → Bool
variable {I : Type*} [Fintype I] [DecidableEq I]

def spin (x : Bool) : ℝ := if x then -1 else 1

noncomputable def edge (t : ℝ) (x y : Bool) := (1 + t * spin x * spin y) / 2
noncomputable def V (t : ℝ) : Matrix (Config I) (Config I) ℝ :=
  Matrix.of fun x y => ∏ i, edge t (x i) (y i)

def flip (b x : Config I) : Config I := fun i => if b i then !(x i) else x i
def parity (x : Config I) := ∏ i, spin (x i)
def U (b : Config I) : Matrix (Config I) (Config I) ℝ :=
  Matrix.of fun x y => if x=flip b y then parity x else 0

theorem flip_twice (b x : Config I) : flip b (flip b x)=x := by
  funext i
  simp [flip]
  split <;> simp

theorem flip_iff (b x y : Config I) : x=flip b y ↔ flip b x=y :=
  ⟨fun h => by rw [h,flip_twice],fun h => by rw [← h,flip_twice]⟩

theorem parity_sq (x : Config I) : parity x * parity x = 1 := by
  rw [parity, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> norm_num [spin]

theorem right_U (b : Config I) (X : Matrix (Config I) (Config I) ℝ) (x y : Config I) :
    (X*U b) x y = X x (flip b y)*parity (flip b y) := by
  simp [Matrix.mul_apply,U]

theorem left_U (b : Config I) (X : Matrix (Config I) (Config I) ℝ) (x y : Config I) :
    (U b*X) x y = parity x*X (flip b x) y := by
  simp only [Matrix.mul_apply,U,Matrix.of_apply,flip_iff b x]
  simp

theorem U_orthogonal (b : Config I) : (U b)ᵀ * U b = 1 := by
  ext x y
  rw [right_U,Matrix.transpose_apply,Matrix.one_apply]
  simp only [U,Matrix.of_apply]
  by_cases h : x=y
  · subst y
    rw [if_pos rfl,if_pos rfl,parity_sq]
  · have ne : flip b y ≠ flip b x := fun e => h (by
      have hh := congrArg (flip b) e
      rw [flip_twice,flip_twice] at hh
      exact hh.symm)
    rw [if_neg ne,if_neg h,zero_mul]

theorem V_symm (t : ℝ) : (V (I:=I) t)ᵀ = V t := by
  ext x y
  simp only [Matrix.transpose_apply,V, Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro i _
  unfold edge
  ring

theorem one_site (t : ℝ) (ht : t ≠ 0) (b x y : Bool) :
    edge t⁻¹ x (if b then !y else y) * spin (if b then !y else y) =
      t⁻¹ * (spin x * edge t (if b then !x else x) y) := by
  cases b <;> cases x <;> cases y <;> norm_num [edge,spin] <;> field_simp <;> ring

theorem V_intertwine (b : Config I) (t : ℝ) (ht : t ≠ 0) :
    V t⁻¹ * U b = (t⁻¹ ^ Fintype.card I) • (U b * V t) := by
  ext x y
  rw [right_U, Matrix.smul_apply, smul_eq_mul, left_U]
  simp only [V,Matrix.of_apply,parity, ← Finset.prod_mul_distrib]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact one_site t ht (b i) (x i) (y i)

theorem D_intertwine (b : Config I) (d : Config I → ℝ)
    (hd : ∀ x, d (flip b x) = (d x)⁻¹) :
    Matrix.diagonal (fun x => (d x)⁻¹) * U b = U b * Matrix.diagonal d := by
  ext x y
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  simp only [U,Matrix.of_apply,flip_iff b x]
  split
  · rename_i h
    rw [← h,hd,mul_comm]
  · simp

theorem inverse_step (b : Config I) (t : ℝ) (ht : t ≠ 0) (d : Config I → ℝ)
    (hd : ∀ x, d (flip b x) = (d x)⁻¹) :
    (Matrix.diagonal (fun x => (d x)⁻¹) * V t⁻¹) * U b =
    (t⁻¹ ^ Fintype.card I) • (U b * (V t * Matrix.diagonal d)ᵀ) := by
  rw [mul_assoc, V_intertwine b t ht, Matrix.mul_smul, ← mul_assoc, D_intertwine b d hd,
      Matrix.transpose_mul,Matrix.diagonal_transpose,V_symm,mul_assoc]

theorem edge_sum (t : ℝ) (ht : t ≠ 0) (x z : Bool) :
    (∑ y : Bool, edge t⁻¹ x y * edge t y z) = if x=z then 1 else 0 := by
  cases x <;> cases z <;> norm_num [Fintype.sum_bool,edge,spin] <;> field_simp <;> ring

theorem V_inverse (t : ℝ) (ht : t ≠ 0) : (V (I:=I) t⁻¹) * V t = 1 := by
  ext x z
  simp only [Matrix.mul_apply,V,Matrix.of_apply,Matrix.one_apply,← Finset.prod_mul_distrib]
  have h := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset Bool))
    (fun i y => edge t⁻¹ (x i) y * edge t y (z i))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp only [edge_sum t ht]
  by_cases he : x=z
  · subst z
    simp
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem full_inverse (t : ℝ) (ht : t ≠ 0) (d : Config I → ℝ)
    (hd : ∀ x, d x ≠ 0) :
    (Matrix.diagonal (fun x => (d x)⁻¹) * V t⁻¹) * (V t * Matrix.diagonal d) = 1 := by
  rw [mul_assoc,← mul_assoc (V t⁻¹),V_inverse t ht, one_mul,Matrix.diagonal_mul_diagonal]
  ext x y
  simp [Matrix.diagonal_apply,Matrix.one_apply,hd]

theorem actual_cone_step (b : Config I) (t : ℝ) (ht : t ≠ 0) (d : Config I → ℝ)
    (hd : ∀ x, d (flip b x) = (d x)⁻¹)
    (X : Matrix (Config I) (Config I) ℝ) :
    (U b)ᵀ * (Matrix.diagonal (fun x => (d x)⁻¹) * V t⁻¹) * U b * (Xᵀ * X) *
      (V t * Matrix.diagonal d) =
    (t⁻¹ ^ Fintype.card I) •
      ((X*(V t * Matrix.diagonal d))ᵀ * (X*(V t * Matrix.diagonal d))) := by
  rw [mul_assoc (U b)ᵀ, inverse_step b t ht d hd, Matrix.mul_smul,
      ← mul_assoc (U b)ᵀ, U_orthogonal, one_mul, Matrix.smul_mul, Matrix.smul_mul,gram_step]

-- q=exp(K). The edge list contains each horizontal bond once.
noncomputable def boltzmann (q : ℝ) (E : Finset (I × I)) (x : Config I) :=
  ∏ e ∈ E, if x e.1=x e.2 then q else q⁻¹

theorem local_flip (q : ℝ) (b c x y : Bool) (hb : b ≠ c) :
    (if (if b then !x else x) = (if c then !y else y) then q else q⁻¹) =
    (if x=y then q else q⁻¹)⁻¹ := by
  cases b <;> cases c <;> cases x <;> cases y <;> simp_all

theorem boltzmann_flip (q : ℝ) (b : Config I) (E : Finset (I × I))
    (he : ∀ e ∈ E, b e.1 ≠ b e.2) (x : Config I) :
    boltzmann q E (flip b x) = (boltzmann q E x)⁻¹ := by
  rw [boltzmann, boltzmann, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro e h
  exact local_flip q (b e.1) (b e.2) (x e.1) (x e.2) (he e h)

theorem boltzmann_ne (q : ℝ) (hq : q ≠ 0) (E : Finset (I × I)) (x : Config I) :
    boltzmann q E x ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  split <;> simp [hq]

theorem actual_normalized (X : Matrix (Config I) (Config I) ℝ) (c : ℝ) (hc : 0 ≤ c) :
    c * mass X ^ 2 ≤ (2^(Fintype.card I) : ℝ)^3 *
      (Matrix.trace (c • (Xᵀ * X))/(2^(Fintype.card I) : ℝ)) := by
  have h := normalized_lower X c hc
  have hcI : (Fintype.card (Config I) : ℝ)=2^Fintype.card I := by
    simp [Config,Fintype.card_fun]
  rw [hcI] at h
  rw [pow_succ (2^(Fintype.card I) : ℝ) 2, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  exact h

#print axioms boltzmann_flip
#print axioms boltzmann_ne
#print axioms actual_normalized
#print axioms V_inverse
#print axioms full_inverse
#print axioms actual_cone_step
#print axioms gram_trace
#print axioms mass_lower
#print axioms normalized_lower
#print axioms gram_step
#print axioms tile_return
#print axioms U_orthogonal
#print axioms inverse_step
end Tile148
