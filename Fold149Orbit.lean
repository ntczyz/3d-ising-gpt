import Tile148

open Tile148 Finset
open scoped BigOperators Matrix
namespace Fold149Orbit
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def applyT (M : Matrix I I ℝ) (x : I → ℝ) := fun i => ∑ j, M i j * x j
def pure (x : I → ℝ) : Matrix I I ℝ := Matrix.of fun i j => x i*x j

theorem pure_transfer (M : Matrix I I ℝ) (x : I → ℝ) :
    Mᵀ * pure x * M = pure (applyT Mᵀ x) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,pure,Matrix.of_apply,applyT]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

theorem rank_step (M U B : Matrix I I ℝ) (x : I → ℝ) (c : ℝ)
    (hs : Mᵀ=M) (h : B*U=c • (U*Mᵀ)) :
    B*(U*pure x)*M = c • (U*pure (applyT M x)) := by
  rw [← mul_assoc, h, Matrix.smul_mul,Matrix.smul_mul,mul_assoc U,
    mul_assoc U,pure_transfer,hs]

theorem rank_return (U : Matrix I I ℝ) (x : I → ℝ) (hu : Uᵀ*U=1) :
    Matrix.trace (Uᵀ*(U*pure x)) = ∑ i, x i^2 := by
  rw [← mul_assoc,hu,one_mul]
  simp [pure,Matrix.trace,Matrix.diag,sq]

theorem row_bound (a b z : ℝ) (ha : 0<a) (hb : 0<b) (hz : 0≤z) :
    z+z ≤ z*b/a + z*a/b := by
  rw [← sub_nonneg]
  have he : z*b/a + z*a/b - (z+z) = z*(b-a)^2/(a*b) := by
    field_simp
    ring
  rw [he]
  positivity

-- A direct Schur test from the positive eigenvector, without a spectral decomposition.
theorem mass_pf (M : Matrix I I ℝ) (v : I → ℝ) (r : ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hs : Mᵀ=M) (hv : ∀ i, 0 < v i)
    (he : ∀ i, applyT M v i = r*v i) :
    mass M ≤ (Fintype.card I : ℝ)*r := by
  let g := fun i j => M i j*v j/v i
  have hb : ∀ i j, M i j+M i j ≤ g i j+g j i := by
    intro i j
    have ht : M j i=M i j := by
      change Mᵀ i j = _
      rw [hs]
    dsimp only [g]
    rw [ht]
    exact row_bound _ _ _ (hv i) (hv j) (hM i j)
  have hg : ∀ i, ∑ j, g i j = r := by
    intro i
    dsimp only [g]
    rw [← Finset.sum_div]
    change applyT M v i / v i = r
    rw [he,mul_div_cancel_right₀ _ (hv i).ne']
  have tot : (∑ i, ∑ j, g i j) = (Fintype.card I : ℝ)*r := by simp [hg]
  have sw : (∑ i, ∑ j, g j i) = (Fintype.card I : ℝ)*r := by
    rw [Finset.sum_comm,tot]
  have h' : (∑ i, ∑ j, (M i j+M i j)) ≤ ∑ i, ∑ j, (g i j+g j i) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j
  simp only [sum_add_distrib,tot,sw] at h'
  unfold mass
  linarith

theorem pair_lower (x : I → ℝ) (p q : I) (hpq : p ≠ q) (he : x p=x q) :
    2*x p^2 ≤ ∑ i, x i^2 := by
  have h := sum_le_sum_of_subset_of_nonneg (f := fun i => x i^2)
    (show ({p,q} : Finset I) ⊆ univ from subset_univ _) (fun i _ _ => sq_nonneg _)
  simp only [sum_pair hpq,← he] at h
  linarith

theorem gram_mass (M : Matrix I I ℝ) :
    mass (M*Mᵀ) = ∑ i, (applyT Mᵀ (fun _ => 1) i)^2 := by
  simp only [mass,applyT, Matrix.mul_apply,Matrix.transpose_apply,mul_one,sq,
    Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem energy_upper (M : Matrix I I ℝ) (v : I → ℝ) (r : ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hs : Mᵀ=M) (hv : ∀ i, 0 < v i)
    (he : ∀ i, applyT M v i = r*v i) :
    (∑ i, (applyT M (fun _ => 1) i)^2) ≤ (Fintype.card I : ℝ)*r^2 := by
  rw [← hs, ← gram_mass]
  apply mass_pf (M*Mᵀ) v
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (hM _ _) (hM _ _)
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  · exact hv
  · intro i
    rw [hs]
    simp only [applyT, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext j
      rw [← Finset.mul_sum]
      change M i j * applyT M v j
      rw [he,mul_left_comm]
    rw [← Finset.mul_sum]
    change r * applyT M v i = _
    rw [he,sq,mul_assoc]

theorem pf_upper (M : Matrix I I ℝ) (v : I → ℝ) (r R : ℝ)
    (hM : ∀ i j, 0 ≤ M i j)
    (he : ∀ i, applyT M v i = r*v i)
    (hu : ∀ i, applyT M (fun _ => 1) i ≤ R)
    (p : I) (hp : 0<v p) (hmax : ∀ j, v j ≤ v p) : r ≤ R := by
  apply le_of_mul_le_mul_right _ hp
  rw [← he]
  calc
    _ ≤ applyT M (fun _ => 1) p * v p := by
      unfold applyT
      rw [Finset.sum_mul]
      exact sum_le_sum (fun j _ => by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hmax j) (hM p j))
    _ ≤ R * v p := mul_le_mul_of_nonneg_right (hu p) hp.le

-- Fixed graph. On a pair of globally reversed configurations the
-- vertical factor after summing that pair is proportional to cosh(K s.t).
theorem minorization (w f : I → ℝ) (C : ℝ) (hc : 0<C)
    (hw : ∀ i, 0 ≤ w i) (hw' : 0 < ∑ i, w i)
    (hf : ∀ i, 1 ≤ f i) (hu : ∀ i, f i ≤ C) (j : I) :
    C⁻¹ * (w j / ∑ i, w i) ≤ w j*f j / ∑ i, w i*f i := by
  have hsum : 0 < ∑ i, w i*f i := lt_of_lt_of_le hw' (Finset.sum_le_sum
    (fun i _ => le_mul_of_one_le_right (hw i) (hf i)))
  have hs : (∑ i, w i*f i) ≤ C * ∑ i, w i := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hu i) (hw i)
  rw [← div_eq_inv_mul, div_div, div_le_div_iff (by positivity) hsum]
  calc
    _ ≤ w j*(C*(∑ i, w i)) := mul_le_mul_of_nonneg_left hs (hw j)
    _ ≤ w j*f j*((∑ i, w i)*C) := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (hw j) (hf j)) (by positivity)

theorem interval_contraction (p q r : I → ℝ) (e a b : ℝ)
    (hp : ∑ j, p j = 1) (hq : ∑ j, q j = 1)
    (hm : ∀ j, e*q j ≤ p j) (ha : ∀ j, a ≤ r j) (hb : ∀ j, r j ≤ b) :
    let mean := e * ∑ j, q j*r j
    mean + (1-e)*a ≤ ∑ j, p j*r j ∧
      (∑ j, p j*r j) ≤ mean+(1-e)*b := by
  have hsum : (∑ j, (p j-e*q j))=1-e := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hp,hq,mul_one]
  dsimp
  rw [← hsum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro j _
    nlinarith [mul_le_mul_of_nonneg_left (ha j) (sub_nonneg.mpr (hm j))]
  · apply Finset.sum_le_sum
    intro j _
    nlinarith [mul_le_mul_of_nonneg_left (hb j) (sub_nonneg.mpr (hm j))]

theorem ratio_update (M : Matrix I I ℝ) (x : I → ℝ)
    (hx : ∀ j, x j ≠ 0) (i : I) :
    applyT M (applyT M x) i / applyT M x i =
      ∑ j, (M i j*x j / applyT M x i) * (applyT M x j/x j) := by
  rw [show applyT M (applyT M x) i = ∑ j, M i j*applyT M x j by rfl, Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [div_mul_div_comm,mul_assoc (M i j),mul_comm (x j),← mul_assoc,
    mul_div_mul_right _ _ (hx j)]

#print axioms minorization
#print axioms interval_contraction
#print axioms ratio_update
#print axioms rank_step
#print axioms rank_return
#print axioms mass_pf
#print axioms pair_lower
#print axioms energy_upper
#print axioms pf_upper
end
end Fold149Orbit

