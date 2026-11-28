import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
namespace Rank30
open scoped BigOperators
-- If every normalized row is the same, its unnormalized table factors.
theorem recover_product {ι κ : Type*} (h : ι → κ → ℝ) (z : ι → ℝ)
    (v : κ → ℝ) (hz : ∀ i, z i ≠ 0)
    (eq : ∀ i j, h i j / z i = v j) (i : ι) (j : κ) :
    h i j = z i*v j := by
  have e := (div_eq_iff (hz i)).mp (eq i j)
  simpa [mul_comm] using e
-- Undoing a column-local/row-local transfer on a product preserves its form.
theorem unmix {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (u v : ι → ℝ)
    (i j : ι) : (∑ k, A i k * (u k * v j)) = (∑ k, A i k*u k)*v j := by
  simp [Finset.sum_mul,mul_assoc]
theorem seam_minor (q a b c d : ℝ) (hq : 0<q) (hq' : q<1)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    0 < (a*c)*(b*d)-(q*a*d)*(q*b*c) := by
  have z : 0< (1-q)*(1+q)*(a*b*c*d) := by
    have z1 := sub_pos.mpr hq'
    positivity
  convert z using 1; ring
theorem product_minor (a b c d : ℝ) : (a*c)*(b*d)-(a*d)*(b*c)=0 := by ring
end Rank30

