import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Speed178Map

namespace Jet187
open Finset
open scoped BigOperators
noncomputable section

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable (M : (X → ℝ) →ₗ[ℝ] ℝ) (f : I → X → ℝ) (w : X → ℝ)

def lin (a : I → ℝ) : X → ℝ := ∑ i, a i • f i

def gram : Matrix I I ℝ := fun i j => M (f i * (w * f j))

def density (a : I → ℝ) : X → ℝ := 1 + w * lin f a

theorem row (a : I → ℝ) (i : I) :
    M (f i * (w * lin f a)) = (gram M f w).mulVec a i := by
  unfold lin
  rw [Finset.mul_sum,Finset.mul_sum,map_sum]
  change _ = ∑ j, M (f i * (w * f j)) * a j
  apply sum_congr rfl
  intro j _
  rw [mul_smul_comm,mul_smul_comm,map_smul,smul_eq_mul,mul_comm]

theorem quadratic (a : I → ℝ) :
    M (lin f a * (w * lin f a)) = ∑ i, a i * (gram M f w).mulVec a i := by
  change M ((∑ i, a i • f i) * (w * lin f a)) = _
  rw [Finset.sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,map_smul,smul_eq_mul,row]

theorem invertible_gram
    (h : ∀ a : I → ℝ, a ≠ 0 → 0 < M (lin f a * (w * lin f a))) :
    IsUnit (gram M f w) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b eq
  by_contra ne
  have pos := h (a-b) (sub_ne_zero.mpr ne)
  rw [quadratic,Matrix.mulVec_sub,eq,sub_self] at pos
  simp at pos

theorem moments (a : I → ℝ) (target : I → ℝ)
    (e : (gram M f w).mulVec a = fun i => target i - M (f i)) :
    ∀ i, M (f i * density f w a) = target i := by
  intro i
  rw [density,mul_add,mul_one,map_add,row,e]
  exact add_sub_cancel _ _

theorem match_finite
    (h : ∀ a : I → ℝ, a ≠ 0 → 0 < M (lin f a * (w * lin f a)))
    (target : I → ℝ) :
    ∃ a : I → ℝ, ∀ i, M (f i * density f w a) = target i := by
  obtain ⟨a,ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (invertible_gram M f w h) (fun i => target i - M (f i))
  exact ⟨a,moments M f w a target ha⟩

theorem positive_density (a b : I → ℝ)
    (cap : ∀ x i, |a i * (w x * f i x)| ≤ b i)
    (small : ∑ i, b i ≤ 1/2) (x : X) :
    1/2 ≤ density f w a x ∧ density f w a x ≤ 3/2 := by
  have p : density f w a x = 1 + ∑ i, a i * (w x * f i x) := by
    simp only [density,lin,Pi.add_apply,Pi.one_apply,Pi.mul_apply,
      sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)
  rw [p]
  have e := abs_le.mp ((abs_sum_le_sum_abs (fun i => a i*(w x*f i x)) univ).trans
    ((sum_le_sum (fun i _ => cap x i)).trans small))
  constructor <;> linarith
#print axioms row
#print axioms quadratic
#print axioms invertible_gram
#print axioms moments
#print axioms match_finite
#print axioms positive_density
end
end Jet187
