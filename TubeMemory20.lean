import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace TubeMemory20
-- p and q are probabilities of the same event under two rows. The ratio
-- of their odds is at most M^2 even after any common positive column tilt.
theorem oddsContraction (M p q : ℝ) (hm : 1 ≤ M) (hq : 0 ≤ q)
    (odds : p*(1-q) ≤ M^2*q*(1-p)) :
    p-q ≤ (M-1)/(M+1) := by
  have h : 0 < M+1 := by linarith
  let b := 1+(M^2-1)*q
  have hb : 0 < b := by dsimp [b]; nlinarith [mul_nonneg (show 0≤M^2-1 by nlinarith) hq]
  apply (le_of_mul_le_mul_right _ hb : p-q ≤ (M-1)/(M+1))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff h).2
  dsimp [b]
  nlinarith [mul_nonneg (sub_nonneg.mpr odds) h.le,
    mul_nonneg (show 0≤M-1 by linarith) (sq_nonneg ((M+1)*q-1))]
-- Sharp in the class of allowed even row potentials: retain two columns
-- and choose rows differing at exactly half of the six sites.
theorem twoColumns (M : ℝ) :
    M/(M+1)-1/(M+1)=(M-1)/(M+1) := by ring

theorem iterateMemory (θ : ℝ) (hθ : 0 ≤ θ) (d : ℕ → ℝ) (hd : d 0 ≤ 1)
    (step : ∀ k, d (k+1) ≤ θ*d k) (k : ℕ) : d k ≤ θ^k := by
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    rw [pow_succ,mul_comm]
    exact (step k).trans (mul_le_mul_of_nonneg_left ih hθ)
-- n=h-2, x=t². The shifted leading term is t¹¹(4n+2)xⁿ.
noncomputable def diagonalTail (x : ℝ) (n : ℕ) : ℝ :=
  x^n*((4*(n:ℝ)+2)+(2-4*(n:ℝ))*x)/(1-x)^2
theorem leadingDiagonalStep (x : ℝ) (hx : x≠1) (n : ℕ) :
    diagonalTail x n - diagonalTail x (n+1)=(4*(n:ℝ)+2)*x^n := by
  have h : 1-x≠0 := by intro he; apply hx; linarith
  simp only [diagonalTail,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp [h]
  ring
end TubeMemory20



