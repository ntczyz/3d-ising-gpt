import Energy225
set_option autoImplicit false
namespace Certificate225
open Finset
theorem var_tail (m : ℝ) (p v e : ℕ→ℝ) (h : ∀i, |p i-v i|≤e i)
    (g : ∀i, 2*e (i+1)≤e i) (u : ∀i, v (i+1)≤v i) (w : ∀i,m≤v i) (n : ℕ) :
    ∑i∈range n,|p (i+1)-p i|≤v 0-m+3*e 0 := by
  have t (k : ℕ) : ∑i∈range k,|p (i+1)-p i|≤v 0-v k+3*(e 0-e k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨a,b⟩ := abs_le.mp (h k)
      obtain ⟨c,d⟩ := abs_le.mp (h (k+1))
      have t' : |p (k+1)-p k|≤v k-v (k+1)+3*(e k-e (k+1)) := by
        rw [abs_le]
        constructor <;> linarith only [a,b,c,d,u k,g k]
      rw [sum_range_succ]
      linarith only [t',ih]
  linarith only [t n,w n,(abs_nonneg _).trans (h n)]

theorem bound_pin (a m M S J s ε : ℝ) (b : M-m≤ε)
    (h : 0≤S-s ∧ S-s≤M-m) (p : |corrected a J-S|≤radius a) :
    |corrected a J-s|≤radius a+ε := by
  rw [abs_le] at p ⊢
  constructor <;> linarith

theorem radiusBound (a b : ℝ) (h : 0≤a) (v : a≤b) : radius a≤2*b := by
  rw [radius,div_le_iff (by positivity)]
  linarith only [v,mul_nonneg h (h.trans v)]

#print axioms var_tail
#print axioms bound_pin
#print axioms radiusBound
end Certificate225
