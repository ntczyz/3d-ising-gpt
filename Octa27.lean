import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Octa27
def tri (h a b : ℤ) := 0<a ∧ 0<b ∧ a+b<h
def box (h a b : ℤ) := 0<a ∧ a<h ∧ 0<b ∧ b<h
-- The added fixed sites on a wall are included, so strict boundaries cause no gap.
def second (h a b : ℤ) := box h a b ∨
  (a=h ∧ 0<b ∧ b<h) ∨ box h (2*h-a) (a+b-h)
def third (h a b : ℤ) := second h a b ∨
  (b=h ∧ 0<a ∧ a<h) ∨ second h (a+b-h) (2*h-b)
theorem first_double (h a b : ℤ) : box h a b ↔
    tri h a b ∨ (a+b=h ∧ 0<a ∧ 0<b) ∨ tri h (h-b) (h-a) := by
  unfold box tri
  omega
theorem second_on_one_side (h a b : ℤ) (s : second h a b) : b<h := by
  unfold second box at s
  omega
theorem third_contains (h a b : ℤ) (s : tri (2*h) a b) : third h a b := by
  unfold tri at s
  unfold third second box
  omega
theorem bisect_second (h a b : ℤ) (s : a<h) : second h a b ↔ box h a b := by
  unfold second box
  omega
theorem bisect_third (h a b : ℤ) (s : b<h) : third h a b ↔ second h a b := by
  unfold third
  constructor
  · intro hk
    rcases hk with k|k|k
    · exact k
    · omega
    · have ht := second_on_one_side _ _ _ k
      omega
  · exact Or.inl
theorem wedgeA (x y z : ℤ) (s : y>z) : (x>y ∧ x>z) ↔ (x>y ∧ y>z) := by omega
theorem wedgeB (x y z : ℤ) (s : x>y) : (x>z ∨ y>z) ↔ (x>y ∧ x>z) := by omega
theorem cap_injective (x y z X Y Z : ℤ) (a : x-y=X-Y) (b : y-z=Y-Z)
    (w : x+y+z=X+Y+Z) : x=X ∧ y=Y ∧ z=Z := by omega
theorem cube_shell_cost (k d : ℝ) (hk : 1≤k) (hd : k^3≤d) :
    1/k^2 + (k^2)^2/d^2 ≤ 2/k^2 := by
  have hp : 0<k := by linarith
  have hp3 : 0<k^3 := by positivity
  have hdp : 0<d := hp3.trans_le hd
  have hh := mul_self_le_mul_self hp3.le hd
  have hc : (k^2)^2*k^2 ≤ d^2 := by nlinarith only [hh]
  have hs := (div_le_div_iff (sq_pos_of_pos hdp) (sq_pos_of_pos hp)).2
    (show (k^2)^2*k^2 ≤ 1*d^2 by simpa using hc)
  calc
    _ ≤ 1/k^2+1/k^2 := add_le_add_left hs _
    _ = _ := by ring
theorem shell_count (k : ℕ) (h : 1≤k) : (k+1)^3-k^3 ≤ 7*k^2 := by
  have h1 : k≤k^2 := by nlinarith [Nat.mul_le_mul_right k h]
  have he : (k+1)^3=k^3+(3*k^2+3*k+1) := by ring
  omega
end Octa27
