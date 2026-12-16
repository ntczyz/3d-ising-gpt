import Shell188
import Mathlib.Tactic.LinearCombination

/-! The first radial interface at the first vertical degree.
a,b mark the two contacts to a common auxiliary spin. z marks its
vertical weight. All unrelated leaves give the spectator term W.
The term linear in ab includes the subtraction from the partition
function. The second part uses the decomposition at the first meeting.
-/
namespace Catalan189
open Shell188 Finset
open scoped BigOperators
variable {A : Type*} [CommRing A]

def numerator (u v a b z W : A) :=
  (1+W)*(1+u*v*a*b)^2 + (u+v*a*b)^2+(v+u*a*b)^2+z*(u*a+v*b)^2

def reduced (u v a b z W : A) :=
  1+W+u^2+v^2 + a*b*(2*u*v*(2+z)-2*u^3*v-2*u*v^3)

theorem cycle (u v a b z W : A) (ha : a^2=0) (hb : b^2=0) :
    numerator u v a b z W = (1+u*v*a*b)^2 * reduced u v a b z W := by
  unfold numerator reduced
  linear_combination
    (v^2*b^2+u^2*z-u^4*v^2*b^2-u^2*v^4*b^2+u^2*b^2-
      4*u^2*v^2*b^2*(2+z-u^2-v^2)-2*u^3*v^3*a*b^3*(2+z-u^2-v^2))*ha+
    (v^2*z)*hb

theorem inverse (u v a b : A) (ha : a^2=0) :
    (1-u*v*a*b)^2 * (1+u*v*a*b)^2 = 1 := by
  linear_combination (u^4*v^4*a^2*b^4-2*u^2*v^2*b^2)*ha

theorem normalized (u v a b z W : A) (ha : a^2=0) (hb : b^2=0) :
    (1-u*v*a*b)^2 * numerator u v a b z W = reduced u v a b z W := by
  rw [cycle u v a b z W ha hb, ← mul_assoc, inverse u v a b ha, one_mul]

theorem equal_leaves (l a b z W : A) (ha : a^2=0) (hb : b^2=0) :
    (1-l*l*a*b)^2 * numerator l l a b z W =
    1+W+2*l^2+a*b*(2*(2+z)*l^2-4*l^4) := by
  rw [normalized l l a b z W ha hb]
  unfold reduced
  ring

/-! The paths are ordered. h n counts the first returns at time n+1
in one quadrant, summed over both orientations. -/
theorem return_unique (h : ℕ → ℚ)
    (decomp : ∀ n, (∑ i ∈ range (n+1), B i*h (n-i)) = B (n+1)) :
    ∀ n, h n = F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eq := (decomp n).trans (renew n).symm
    rw [sum_range_succ', sum_range_succ'] at eq
    have rest : (∑ i ∈ range n, B (i+1)*h (n-(i+1))) =
                ∑ i ∈ range n, B (i+1)*F (n-(i+1)) := by
      refine sum_congr rfl ?_
      intro i hi
      have l := mem_range.mp hi
      rw [ih (n-(i+1)) (by omega)]
    simp only [rest,base,one_mul,Nat.sub_zero] at eq
    exact add_left_cancel eq

def cat (n : ℕ) := B n / ((n:ℚ)+1)

theorem first_count (n : ℕ) : F n=2*cat n := by
  unfold cat F
  apply mul_right_cancel₀ (by positivity : (n:ℚ)+1 ≠ 0)
  rw [mul_assoc 2,div_mul_cancel₀ _ (by positivity)]
  linarith only [central n]

theorem shell_weight (h : ℕ → ℚ)
    (decomp : ∀ n, (∑ i ∈ range (n+1), B i*h (n-i)) = B (n+1))
    (n : ℕ) :
    4*(-4)*(h (n+1)/2) = -16*cat (n+1) := by
  rw [return_unique h decomp, first_count]
  ring

#print axioms normalized
#print axioms equal_leaves
#print axioms return_unique
#print axioms first_count
#print axioms shell_weight
end Catalan189
