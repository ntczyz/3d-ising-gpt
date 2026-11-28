import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Octa25
theorem mix_cancel (r p q Q U V G : ℝ) (a : U=2*r*(p-q))
    (b : V=4*r*(p-Q)) (h : V=2*U-G) :
    G=4*r*(Q-q) ∧ 2*r*(p-(2*Q-q))=U-G := by
  constructor <;> nlinarith
theorem future (u g : ℕ → ℝ) (a d : ℝ) 
    (step : ∀ j, 2*u j=g j+u (j+1)) (band : ∀ j, |g j-a|≤d)
    (j k : ℕ) :
    (2:ℝ)^k*|u j-a| ≤ ((2:ℝ)^k-1)*d+|u (j+k)-a| := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have he : 2*(u j-a)=(g j-a)+(u (j+1)-a) := by linarith [step j]
    have hh := abs_add (g j-a) (u (j+1)-a)
    rw [←he, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    have hp : 0≤(2:ℝ)^k := by positivity
    have h := mul_le_mul_of_nonneg_left (hh.trans (add_le_add_right (band j) _)) hp
    rw [pow_succ]
    have i : j+(k+1)=(j+1)+k := by omega
    rw [i]
    linarith [ih (j+1),h, mul_add ((2:ℝ)^k) d |u (j+1)-a|,
      mul_assoc ((2:ℝ)^k) 2 |u j-a|]
theorem stable (w : ℕ → ℝ) (b : ℝ) (h : ∀ i, |w (i+1)|≤|w i|/2+b) (k : ℕ) :
    |w k|≤ |w 0|/(2:ℝ)^k+2*b*(1-(1:ℝ)/2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi := h k
    rw [pow_succ]
    have hp : (2:ℝ)^k ≠ 0 := by positivity
    calc
      _ ≤ (|w 0|/(2:ℝ)^k+2*b*(1-(1:ℝ)/2^k))/2+b := by linarith
      _ = _ := by field_simp [hp]; ring
theorem readout (p x c e : ℝ) (h : |p-c|≤e) : |p-x|≤|c-x|+e := by
  calc
    _ = |(p-c)+(c-x)| := by ring_nf
    _ ≤ _ := (abs_add _ _).trans (by linarith)
theorem odd_shell (n : ℕ) : 2*(n/2)≤n ∧ n≤2*(n/2)+1 := by omega
end Octa25
