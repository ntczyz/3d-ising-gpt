import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace HexTube9
def label (x y : ℤ) := (x-7*y)%19
theorem complete_label (x y u v : ℤ) : label x y=label u v ↔
    ∃ a b : ℤ, u-x=19*a+7*b ∧ v-y=b := by
  unfold label
  constructor
  · intro h
    exact ⟨(u-7*v)/19-(x-7*y)/19,v-y,by omega,rfl⟩
  · rintro ⟨a,b,hu,hv⟩
    omega

theorem shortest (a b : ℤ) (h : a≠0 ∨ b≠0) :
    10 ≤ |19*a+7*b|+|b|+|19*a+8*b| := by
  by_contra hn
  have n₁ := abs_nonneg (19*a+7*b)
  have n₂ := abs_nonneg (19*a+8*b)
  have hb := abs_le.mp (show |b|≤9 by omega)
  have ha := abs_le.mp (show |19*a+7*b|≤9 by have := abs_nonneg b; omega)
  have hlo : -4≤a := by omega
  have hhi : a≤4 := by omega
  obtain ⟨bl,bu⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num at *

def port (x : ℤ) := x%19=0 ∨ x%19=1 ∨ x%19=12
theorem rotate_ports (x : ℤ) : port x ↔ port (7*x-7) := by
  unfold port
  omega
end HexTube9
