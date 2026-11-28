import LimitWall130
import Mathlib.Tactic.Positivity

namespace LexOrder130
open scoped BigOperators
noncomputable section

private theorem impossible (x b s : ℝ) (hx : 0<x) (hb : 0≤b)
    (lo : x*(4*(b+1))≤s) (hi : s≤2*x*b) : False := by
  nlinarith only [lo,hi,mul_nonneg hx.le hb,hx]

-- An order comparison on a positive real interval determines the first unequal
-- Taylor coefficient. The proof uses the actual uniform coefficient remainder.
theorem ordered {r b : ℝ} (hr : 0<r) (hb : 0≤b)
    (A B : Nat → ℝ) (hA : LimitWall130.Budget A r b) (hB : LimitWall130.Budget B r b)
    (order : ∀ x : ℝ,0<x → x<r → (∑' j : Nat,A j*x^j)≤∑' j : Nat,B j*x^j)
    (k : Nat) (common : ∀ j<k,A j=B j) : A k≤B k := by
  by_contra! gap
  let d := A k-B k
  have hd : 0<d := sub_pos.mpr gap
  let x := min (r/2) (d*r^(k+1)/(4*(b+1)))
  have den : 0<4*(b+1) := by linarith
  have hx : 0<x := lt_min (by linarith) (div_pos (mul_pos hd (pow_pos hr _)) den)
  have xr : x<r := (min_le_left _ _).trans_lt (by linarith)
  have small : x*(4*(b+1))≤d*r^(k+1) := (le_div_iff den).mp (min_le_right _ _)
  have hn : ‖x‖≤r := by rw [Real.norm_eq_abs,abs_of_pos hx]; exact xr.le
  have a := LimitWall130.remainder hr hA x hn (k+1)
  have bnd := LimitWall130.remainder hr hB x hn (k+1)
  have eq : (∑ j ∈ Finset.range k,A j*x^j)=∑ j ∈ Finset.range k,B j*x^j :=
    Finset.sum_congr rfl (fun j hj => by rw [common j (Finset.mem_range.mp hj)])
  rw [Real.norm_eq_abs,abs_le] at a bnd
  simp only [Real.norm_eq_abs,abs_of_pos hx] at a bnd
  rw [Finset.sum_range_succ,eq] at a
  rw [Finset.sum_range_succ] at bnd
  have ord := order x hx xr
  have cmp : d*x^k≤2*((x/r)^(k+1)*b) := by
    change (A k-B k)*x^k≤_
    rw [sub_mul]; linarith only [a.1,bnd.2,ord]
  rw [div_pow] at cmp
  have clear : d*x^k*r^(k+1)≤2*(x^(k+1)*b) := by
    apply (le_div_iff (pow_pos hr _)).mp
    convert cmp using 1
    ring
  rw [pow_succ x] at clear
  have cmp' : x^k*(d*r^(k+1))≤x^k*(2*x*b) := by linarith only [clear]
  have result := (mul_le_mul_left (pow_pos hx k)).mp cmp'
  exact impossible x b _ hx hb small result

end
end LexOrder130
