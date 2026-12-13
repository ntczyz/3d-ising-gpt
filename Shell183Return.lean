import Shell183Exclude
namespace Shell183
open Finset

/-- Gosper certificate with T(n,k) = choose(n,k)^2 * choose(2*k,k). -/
theorem certificate (n k : ℝ) :
    n^4 - (10*n^2-10*n+3)*(n-k)^2 + 9*(n-k)^2*(n-k-1)^2 =
    2*(2*k+1)*(n-k)^2*(3*(k+1)-4*n) - k^3*(3*k-4*n) := by ring

theorem telescope (n : ℕ) (T : ℕ → ℝ)
    (shift : ∀ k ∈ range (n+1),
      ((k:ℝ)+1)^3*T (k+1) = 2*(2*(k:ℝ)+1)*((n:ℝ)-k)^2*T k)
    (last : T (n+1) = 0) :
    (∑ k ∈ range (n+1), ((n:ℝ)^4 - (10*(n:ℝ)^2-10*n+3)*((n:ℝ)-k)^2 +
      9*((n:ℝ)-k)^2*((n:ℝ)-k-1)^2)*T k) = 0 := by
  let H := fun k : ℕ => (k:ℝ)^3*(3*k-4*n)*T k
  calc
    _ = ∑ k ∈ range (n+1), (H (k+1) - H k) := by
      apply sum_congr rfl
      intro k hk
      rw [certificate]
      dsimp [H]
      push_cast
      have t := congrArg (fun z : ℝ => z*(3*((k:ℝ)+1)-4*n)) (shift k hk)
      dsimp only at t
      linarith only [t]
    _ = H (n+1) - H 0 := sum_range_sub H (n+1)
    _ = 0 := by simp [H,last]

theorem compare (n a b d : ℝ) (hn : 3 ≤ n) (hb : 0 ≤ b)
    (rec : 9*n^2*d = (10*n^2-10*n+3)*b - (n-1)^2*a)
    (lo : (n-2)*a ≤ (n-1)*b) (hi : n*b ≤ (n-1)*a) :
    (n-1)*b ≤ n*d ∧ (n+1)*d ≤ n*b := by
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 9*n*(n-2) by
      exact mul_pos (by linarith) (by linarith))
    have aux := mul_le_mul_of_nonneg_left lo (sq_nonneg (n-1))
    have good := mul_nonneg (show 0 ≤ 2*n-5 by linarith) hb
    have h := congrArg (fun z => (n-2)*z) rec
    dsimp only at h
    linarith only [aux,good,h]
  · apply le_of_mul_le_mul_left _ (show 0 < 9*n^2 by
      have : 0 < n := by linarith
      positivity)
    have aux := mul_le_mul_of_nonneg_left hi
      (mul_nonneg (show 0 ≤ n+1 by linarith) (show 0 ≤ n-1 by linarith))
    have good := mul_nonneg (show 0 ≤ 3*(2*n-1) by linarith) hb
    have h := congrArg (fun z => (n+1)*z) rec
    dsimp only at h
    linarith only [aux,good,h]

theorem probability (U : ℕ → ℝ) (one : U 1 = 1/3) (two : U 2 = 5/27)
    (rec : ∀ j : ℕ, let n : ℝ := j+3
      9*n^2*U (j+3) = (10*n^2-10*n+3)*U (j+2) - (n-1)^2*U (j+1)) (j : ℕ) :
    1/3 ≤ ((j:ℝ)+1)*U (j+1) ∧ ((j:ℝ)+2)*U (j+1) ≤ 1 := by
  suffices h : ∀ i : ℕ, 1/3 ≤ ((i:ℝ)+1)*U (i+1) ∧ ((i:ℝ)+2)*U (i+1) ≤ 1 ∧
      ((i:ℝ)+1)*U (i+1) ≤ ((i:ℝ)+2)*U (i+2) ∧
      ((i:ℝ)+3)*U (i+2) ≤ ((i:ℝ)+2)*U (i+1) from ⟨(h j).1,(h j).2.1⟩
  intro i
  induction i with
  | zero => norm_num [one,two]
  | succ i ih =>
    obtain ⟨p,q,s,t⟩ := ih
    have b := p.trans s
    have bp : 0 ≤ U (i+2) := le_of_mul_le_mul_left (by linarith only [b])
      (show (0:ℝ) < i+2 by linarith)
    have step := compare (i+3) (U (i+1)) (U (i+2)) (U (i+3)) (by linarith) bp
      (rec i) (by linarith only [s]) (by linarith only [t])
    rw [Nat.cast_succ]
    exact ⟨by linarith only [b], by linarith only [t,q], by linarith only [step.1],
      by linarith only [step.2]⟩

end Shell183
#print axioms Shell183.certificate
#print axioms Shell183.telescope
#print axioms Shell183.compare
#print axioms Shell183.probability
