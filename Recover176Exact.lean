import Recover176Tail
import Mathlib.Analysis.SpecificLimits.Basic
namespace Recover176
open InverseLimit148 Finset Filter
open scoped BigOperators Topology
noncomputable section

variable (μ : ℕ → Spectrum) (c : ℕ → ℝ)
    (hc : ∀ n : ℕ, Tendsto (fun l => moment (μ l) n) atTop (𝓝 (c n)))

theorem certificate {d s : ℕ} (hd : 0<d) (hs : s≤d)
    (q k j r : ℕ) (hk : 0 < k) (hj : k*q ≤ j)
    (B : ℝ) (hu : ∀ᶠ l in atTop, invMoment (μ l) (d*q) ≤ B) :
    0 ≤ c (d*r+s) - partialSum d s (stride d c) r j ∧
    c (d*r+s) - partialSum d s (stride d c) r j ≤ B/(k:ℝ)^q := by
  have h := limit_sandwich μ c hc hd hs r j
  refine ⟨sub_nonneg.mpr h.1,?_⟩
  have b := (sub_le_iff_le_add'.mpr h.2).trans
    (mul_le_of_le_one_left (limit_gap μ c hc d r j) (wt_bound hd hs j).2)
  apply b.trans
  rw [le_div_iff (by positivity : (0:ℝ)<(k:ℝ)^q),mul_comm]
  exact limit_tail μ c hc d q k j r hj B hu

theorem recover {d s : ℕ} (hd : 0<d) (hs : s≤d) (r : ℕ)
    (B : ℝ) (hu : ∀ᶠ l in atTop, invMoment (μ l) d ≤ B) :
    Tendsto (partialSum d s (stride d c) r) atTop (𝓝 (c (d*r+s))) := by
  have low : Tendsto (fun j : ℕ => c (d*r+s)-B/j) atTop (𝓝 (c (d*r+s))) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=c (d*r+s))).sub
      (tendsto_const_div_atTop_nhds_zero_nat B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with j hj
    have b := (certificate μ c hc hd hs 1 j j r hj (by simp) B (by simpa using hu)).2
    rw [pow_one] at b
    exact sub_le_comm.mp b
  · exact eventually_of_forall (fun j => (limit_sandwich μ c hc hd hs r j).1)

theorem all_rates {d s : ℕ} (hd : 0<d) (hs : s≤d)
    (up : ∀ m : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ l ≥ N, invMoment (μ l) (2*m) ≤ C)
    (q : ℕ) :
    ∃ B : ℝ, ∀ k ≥ 1, ∀ r : ℕ,
      0 ≤ c (d*r+s)-partialSum d s (stride d c) r (k*q) ∧
      c (d*r+s)-partialSum d s (stride d c) r (k*q) ≤ B/(k:ℝ)^q := by
  obtain ⟨B,hB⟩ := even_bounds μ up (d*q)
  exact ⟨B,fun k hk r => certificate μ c hc hd hs q k (k*q) r hk le_rfl B
    (eventually_of_forall hB)⟩

theorem local_energy {d : ℕ} (hd : 0<d)
    (B : ℝ) (hu : ∀ᶠ l in atTop, invMoment (μ l) d ≤ B)
    (u : ℝ) (hu0 : c 0=1-u^2) :
    Tendsto (fun j => 1-partialSum d 0 (stride d c) 0 j) atTop (𝓝 (u^2)) := by
  have h := recover μ c hc hd (Nat.zero_le d) 0 B hu
  simpa only [mul_zero,zero_add,hu0,sub_sub_cancel] using (tendsto_const_nhds (x:=(1:ℝ))).sub h

theorem positive_distances {C D : ℕ → ℝ} (agree : ∀ i ≥ 1, C i = D i)
    (d s r j : ℕ) : partialSum d s C r j = partialSum d s D r j := by
  have h (k a : ℕ) (ha : 1 ≤ a) : dif C k a = dif D k a := by
    induction k generalizing a with
    | zero => exact agree a ha
    | succ k ih => exact congrArg₂ (· - ·) (ih _ ha) (ih _ (by omega : 1 ≤ a+1))
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [partialSum,partialSum,ih,h j (r+1) (by omega)]

#print axioms certificate
#print axioms recover
#print axioms all_rates
#print axioms local_energy
#print axioms positive_distances
end
end Recover176
