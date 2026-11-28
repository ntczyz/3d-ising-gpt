import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace Growth96
open BigOperators

-- b(p) is the log weight of the pinned entrance relative to the free one.
-- Its increment d(p) equals the logarithm of the two growth ratios' quotient.
theorem sum_increments (b d : ℕ → ℝ) (h : ∀ p, b (p+1)=b p+d p) (q n : ℕ) :
    (∑ i ∈ Finset.range n, d (q+i)) = b (q+n)-b q := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← Nat.add_assoc, h (q+n)]
      ring

theorem window_bound (b d : ℕ → ℝ) (h : ∀ p, b (p+1)=b p+d p)
    (hd : Antitone d) (q n last : ℕ) (bound : q+n≤last+1) :
    (n:ℝ)*d last ≤ b (q+n)-b q := by
  rw [← sum_increments b d h q n]
  calc
    (n:ℝ)*d last = ∑ _i ∈ Finset.range n, d last := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => hd (by
      have := Finset.mem_range.mp hi
      omega)

theorem finite_rate (b d : ℕ → ℝ) (h : ∀ p, b (p+1)=b p+d p)
    (hd : Antitone d) (hzero : b 0=0) (B : ℝ) (cap : ∀ p, b p≤B) (p : ℕ) :
    ((p+1:ℕ):ℝ)*d p ≤ B := by
  have hh := window_bound b d h hd 0 (p+1) p (by omega)
  simpa [hzero] using hh.trans (by simpa [hzero] using cap (p+1))

-- If b tends to a finite limit, the RHS is a vanishing tail.
theorem dyadic_tail (b d : ℕ → ℝ) (h : ∀ p, b (p+1)=b p+d p)
    (hd : Antitone d) (p : ℕ) :
    (p:ℝ)*d (2*p) ≤ b (2*p)-b p := by
  simpa [two_mul] using window_bound b d h hd p p (2*p) (by omega)

open Filter Topology

theorem little_o (b d : ℕ → ℝ) (h : ∀ p, b (p+1)=b p+d p)
    (hd : Antitone d) (hn : ∀ p, 0≤d p) (L : ℝ)
    (lim : Tendsto b atTop (𝓝 L)) :
    Tendsto (fun p : ℕ => (p:ℝ)*d p) atTop (𝓝 0) := by
  have half : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 (fun m => ?_)
    filter_upwards [eventually_ge_atTop (2*m)] with n hnm
    omega
  have islim : Tendsto (fun n : ℕ => 2*(b n-b (n/2))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (lim.sub (lim.comp half)).const_mul 2
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (hn n)) (fun n => ?_) islim
  have eqn : n/2+(n-n/2)=n := by omega
  have hb := window_bound b d h hd (n/2) (n-n/2) n (by omega)
  rw [eqn] at hb
  have size : (n:ℝ) ≤ 2*((n-n/2:ℕ):ℝ) := by
    exact_mod_cast (show n ≤ 2*(n-n/2) by omega)
  linarith [mul_le_mul_of_nonneg_right size (hn n)]

theorem bounded_little_o (b d : ℕ → ℝ) (h : ∀ p, b (p+1)=b p+d p)
    (hd : Antitone d) (hn : ∀ p, 0≤d p) (B : ℝ) (cap : ∀ p, b p≤B) :
    Tendsto (fun p : ℕ => (p:ℝ)*d p) atTop (𝓝 0) := by
  apply little_o b d h hd hn (⨆ n, b n)
  apply tendsto_atTop_ciSup
  · apply monotone_nat_of_le_succ
    intro p
    rw [h p]
    linarith [hn p]
  · exact ⟨B, fun _ ⟨n, e⟩ => e ▸ cap n⟩

end Growth96
