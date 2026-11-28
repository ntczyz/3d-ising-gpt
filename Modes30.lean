import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Modes30
open scoped BigOperators
-- A,B,C,D are the two-spin weights after removing their direct bond.
theorem restored (q A B C D : ℝ) (hq : 0<q) (hq1 : q<1)
    (hB : 0<B) (hC : 0<C) (h : B*C ≤ A*D) : 0<A*D-(q*B)*(q*C) := by
  have hp := mul_pos (mul_pos (sub_pos.mpr hq1) (show 0<1+q by linarith)) (mul_pos hB hC)
  nlinarith
noncomputable def meanPlus (q a b c d : ℝ) := (-q*a+q*b-c+d)/(q*a+q*b+c+d)
noncomputable def meanMinus (q a b c d : ℝ) := (-a+b-q*c+q*d)/(a+b+q*c+q*d)
theorem increment (q a b c d : ℝ) (h₁ : q*a+q*b+c+d≠0)
    (h₂ : a+b+q*c+q*d≠0) :
    meanPlus q a b c d - meanMinus q a b c d =
    2*(1-q^2)*(a*d-b*c)/((q*a+q*b+c+d)*(a+b+q*c+q*d)) := by
  unfold meanPlus meanMinus
  field_simp
  ring
theorem strictInfluence (q a b c d : ℝ) (hq : 0<q) (hq1 : q<1)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (hpair : 0<a*d-b*c) :
    meanMinus q a b c d < meanPlus q a b c d := by
  have h₁ : 0<q*a+q*b+c+d := by positivity
  have h₂ : 0<a+b+q*c+q*d := by positivity
  have h₃ : 0<1-q^2 := by nlinarith [mul_pos (sub_pos.mpr hq1) (show 0<1+q by linarith)]
  apply sub_pos.mp
  rw [increment q a b c d h₁.ne' h₂.ne']
  positivity

theorem walshSingle {ι : Type*} [Fintype ι] [Nonempty ι]
    (plus minus : ι → ℝ) (h : ∀ i, minus i < plus i) :
    0 < ∑ i, (plus i-minus i) :=
  Finset.sum_pos (fun i _ => sub_pos.mpr (h i)) Finset.univ_nonempty

-- Coefficient at the old interior spin times the new column's upper spin.
theorem missing (t a b c d : ℝ) (ht : 0<t) (ha : 0<a) (hb : 0<b)
    (hc : 0≤c) (hd : 0≤d) : 0<t*(a*b+c*d) :=
  mul_pos ht (add_pos_of_pos_of_nonneg (mul_pos ha hb) (mul_nonneg hc hd))

-- On each orbit under independently flipping both blocks, the even-even term
-- and the constant disappear against the odd-odd test.
theorem parity (u s t constant even odd : ℝ) :
    u*s*((constant+t*odd+t^2*even)-(constant-t*odd+t^2*even)-
    (constant-t*odd+t^2*even)+(constant+t*odd+t^2*even)) =
    4*t*u*s*odd := by ring
-- Any fixed-mode closure before the last unsown transfer is constant on
-- interior fibres, after division by the common product state.
theorem fibre (m p r a b c d : ℝ) (hm : m≠0)
    (hp : m*p=a+b+c+d) (hr : m*r=a+b+c+d) : p=r := by
  exact mul_left_cancel₀ hm (hp.trans hr.symm)
theorem projected {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X m p c : ι → ℝ) (Y n r d : κ → ℝ) (t : ℝ) :
    (∑ i, ∑ j, X i*Y j*(1+t*(m i*n j+p i*r j)+t^2*c i*d j)) =
    (∑ i, X i)*(∑ j, Y j)+
    (∑ i, t*X i*m i)*(∑ j, Y j*n j)+
    (∑ i, t*X i*p i)*(∑ j, Y j*r j)+
    (∑ i, t^2*X i*c i)*(∑ j, Y j*d j) := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
end Modes30




