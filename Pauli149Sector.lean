import Pauli149Reach
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148 Diagonal148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

-- The two per-site bits are (s, if s then black else f).
def bit (z : Config I) (x : Label I) (i : I) : Bool × Bool :=
    (decide (i ∈ x.1),if i ∈ x.1 then z i else x.2 i)

theorem coded (z : Config I) (x : Label I) :
    grade z x = (∏ i, spin (bit z x i).1, ∏ i, spin (bit z x i).2) := by
  have h (i : I) : spin (bit z x i).1 = if i ∈ x.1 then spin true else 1 := by
    by_cases h : i ∈ x.1 <;> simp [bit,h,spin]
  have k (i : I) : spin (bit z x i).2 = if i ∈ x.1 then spin (z i) else spin (x.2 i) := by
    by_cases h : i ∈ x.1 <;> simp [bit,h]
  have seteq : univ.filter (fun i => i ∉ x.1) = univ \ x.1 := by ext i; simp
  simp_rw [h,k]
  rw [←prod_filter, prod_ite, seteq]
  simp [grade,qsign,chi,color]

def opp : Config I := fun _ => true

theorem spin_flipped (F x : Config I) (i : I) :
    spin (Tile148.flip F x i) = spin (F i)*spin (x i) := by
  cases a : F i <;> cases b : x i <;> norm_num [Tile148.flip,a,b,spin]

theorem chi_flip (S : Finset I) (F x : Config I) :
    chi S (Tile148.flip F x) = chi S F * chi S x := by
  simp only [chi,color,spin_flipped,prod_mul_distrib]

theorem parity_flip (F x : Config I) :
    parity (Tile148.flip F x) = parity F * parity x := by
  simp only [parity,spin_flipped,prod_mul_distrib]

theorem spin_commute (F G x : Config I) :
    Tile148.flip F (Tile148.flip G x) = Tile148.flip G (Tile148.flip F x) := by
  funext i
  cases a : F i <;> cases b : G i <;> simp [Tile148.flip,a,b]

def shifted (z : Config I) (u : Label I) : Mat I := (U z)ᵀ * word u.1 u.2

theorem shifted_apply (z : Config I) (u : Label I) (x y : Config I) :
    shifted z u x y =
    if Tile148.flip u.2 (Tile148.flip z x)=y then
      parity (Tile148.flip z x) * chi u.1 (Tile148.flip z x) else 0 := by
  rw [shifted,Matrix.mul_apply, sum_eq_single (Tile148.flip z x)]
  · simp [U,word]
  · intro a _ ha
    simp [U,ha]
  · simp

theorem phase (z F x : Config I) (S : Finset I) :
    parity (Tile148.flip F x) * chi S (Tile148.flip F x) =
       (parity z * qsign z (S,F)) *
       (parity (Tile148.flip z x) * chi S (Tile148.flip z x)) := by
  rw [qsign_aux,parity_flip,chi_flip,parity_flip,chi_flip]
  calc
    _ = (parity F * parity x * (chi S F * chi S x)) *
          (parity z * parity z) * chi S z ^ 2 := by rw [parity_sq,chi_sq,mul_one,mul_one]
    _ = _ := by ring

theorem shifted_transpose (z : Config I) (u : Label I) :
    (shifted z u)ᵀ = (parity z * (grade z u).2) • shifted z u := by
  ext x y
  rw [Matrix.transpose_apply, shifted_apply,Matrix.smul_apply,smul_eq_mul,shifted_apply]
  have h : Tile148.flip u.2 (Tile148.flip z y)=x ↔
      Tile148.flip u.2 (Tile148.flip z x)=y := by
    rw [spin_commute u.2 z y,←flip_iff,←flip_iff]
    simp only [eq_comm]
  simp only [h]
  split
  · rename_i hi
    subst y
    rw [spin_commute z u.2,flip_twice]
    exact phase _ _ _ _
  · rw [mul_zero]

theorem simultaneous (z : Config I) (u : Label I) (x y : Config I) :
    shifted z u (Tile148.flip opp x) (Tile148.flip opp y) =
      (parity (opp : Config I) * (grade z u).1)*shifted z u x y := by
  have h (v : Config I) : Tile148.flip opp v=Tile148.flip opp y ↔ v=y := by
    rw [←flip_iff,flip_twice]
  rw [shifted_apply, shifted_apply, spin_commute z opp x, spin_commute u.2 opp]
  simp only [h]
  split
  · rw [parity_flip, chi_flip]
    rw [show (grade z u).1=chi u.1 opp from rfl]
    ring
  · rw [mul_zero]

-- Any symmetric diagonal dressing preserves the transpose sign. A spin-flip
-- invariant dressing also preserves the other sector.
def dressed (z : Config I) (u : Label I) (d : Config I → ℝ) : Mat I :=
    Matrix.diagonal d * shifted z u * Matrix.diagonal d

theorem dressed_transpose (z : Config I) (u : Label I) (d : Config I → ℝ) :
    (dressed z u d)ᵀ = (parity z * (grade z u).2) • dressed z u d := by
  rw [dressed, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    shifted_transpose,Matrix.smul_mul,Matrix.mul_smul,mul_assoc]

theorem dressed_flip (z : Config I) (u : Label I) (d : Config I → ℝ)
    (inv : ∀ x, d (Tile148.flip opp x)=d x) (x y : Config I) :
    dressed z u d (Tile148.flip opp x) (Tile148.flip opp y) =
      (parity (opp : Config I) * (grade z u).1)*dressed z u d x y := by
  simp only [dressed, Matrix.mul_diagonal, Matrix.diagonal_mul, inv, simultaneous]
  ring

theorem plane_invariant (t : ℝ) (E : Finset (I × I)) (x : Config I) :
    plane t E (Tile148.flip opp x) = plane t E x := by
  apply prod_congr rfl
  intro e _
  simp [flip_pair,opp]

def plus : Config I := fun _ => false

def dressedColor (z : Config I) (u : Label I) (d : Config I → ℝ) : Mat I :=
  chi u.1 z • dressed z u d

theorem all_plus_row (z : Config I) (u : Label I) (d : Config I → ℝ) (y : Config I) :
    dressedColor z u d plus y =
      if Tile148.flip u.2 z=y then parity z * d plus * d y else 0 := by
  have h : Tile148.flip z plus=z := by
    funext i
    cases hz : z i <;> simp [Tile148.flip,hz,plus]
  rw [dressedColor, Matrix.smul_apply, smul_eq_mul,dressed,Matrix.mul_diagonal,
      Matrix.diagonal_mul,shifted_apply,h]
  split
  · linear_combination (parity z * d plus * d y) * chi_sq u.1 z
  · ring

theorem all_plus_positive (z : Config I) (u : Label I) (d Ω : Config I → ℝ)
    (hd : ∀ x, 0<d x) (hΩ : ∀ x, 0<Ω x) :
    0 < parity z * act plus Ω (dressedColor z u d) := by
  simp only [act,all_plus_row, ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  simp only [←mul_assoc,parity_sq,one_mul]
  exact mul_pos (mul_pos (hd _) (hd _)) (hΩ _)

theorem positive_mixture {J : Type*} (z : Config I) (u : J → Label I) (d Ω : Config I → ℝ)
    (hd : ∀ x, 0<d x) (hΩ : ∀ x, 0<Ω x) (A : Finset J) (w : J → ℝ)
    (nn : ∀ i ∈ A, 0 ≤ w i) (nz : ∃ i ∈ A, 0<w i) :
    0 < parity z * act plus Ω (∑ i ∈ A, w i • dressedColor z (u i) d) := by
  rw [act_sum,mul_sum]
  apply sum_pos'
  · intro i hi
    rw [act_smul,mul_left_comm]
    exact mul_nonneg (nn i hi) (all_plus_positive z _ _ _ hd hΩ).le
  · obtain ⟨i,hi,hp⟩ := nz
    refine ⟨i,hi,?_⟩
    rw [act_smul,mul_left_comm]
    exact mul_pos hp (all_plus_positive z _ _ _ hd hΩ)

#print axioms all_plus_row
#print axioms all_plus_positive
#print axioms positive_mixture
#print axioms coded
#print axioms shifted_transpose
#print axioms simultaneous
#print axioms dressed_transpose
#print axioms dressed_flip
#print axioms plane_invariant
end
end Pauli149
