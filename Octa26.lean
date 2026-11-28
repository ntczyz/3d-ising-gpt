import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Octa26
open scoped BigOperators
-- Reflection E[s_x | separator]^2 = E[s_x s_ref(x)] is averaged with the actual separator law.
theorem averaged_reflection {ι : Type*} (s : Finset ι) (w a b c : ι → ℝ)
    (free : ℝ) (hw : ∀ i∈s, 0≤w i) (norm : ∑ i ∈ s, w i = 1)
    (field : ∀ i∈s, c i-a i*b i ≤ free) :
    2*((∑ i ∈ s, w i*c i)-free) ≤
      (∑ i ∈ s, w i*(a i)^2)+(∑ i ∈ s, w i*(b i)^2) := by
  have h : ∀ i∈s, w i*(2*(c i-free)) ≤ w i*((a i)^2+(b i)^2) := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    nlinarith [field i hi,sq_nonneg (a i-b i)]
  have H := Finset.sum_le_sum h
  simp only [mul_sub, mul_add] at H
  have eq : ∀ i, w i*(2*c i)=2*(w i*c i) := by intro i; ring
  have eq2 : ∀ i, w i*(2*free)=2*(w i*free) := by intro i; ring
  simp_rw [eq,eq2] at H
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    norm, one_mul, Finset.sum_add_distrib] at H
  linarith
theorem squared_modulus (lo a b hi m x y : ℝ) (rangeA : lo≤a ∧ a≤hi)
    (rangeB : lo≤b ∧ b≤hi) (field : hi-x*y≤lo)
    (mx : 0≤x ∧ x≤m) (my : 0≤y ∧ y≤m) : |a-b|≤m^2 := by
  have prod := mul_le_mul mx.2 my.2 my.1 (mx.1.trans mx.2)
  rw [abs_le]
  constructor <;> nlinarith [rangeA.1,rangeA.2,rangeB.1,rangeB.2]
def refl (b x y z : ℤ) := (y+b,x-b,z)
theorem reflection_preserves_seam (b x y z : ℤ) :
    (refl b x y z).1+(refl b x y z).2.1+(refl b x y z).2.2=x+y+z ∧
    (refl b x y z).1-(refl b x y z).2.1-b= -(x-y-b) := by
  unfold refl
  constructor <;> simp <;> ring
end Octa26
