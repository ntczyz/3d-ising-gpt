import NoEquation148
import Mathlib.Analysis.SpecificLimits.Normed

/-! Eliminate the negative-axis sampling convergence hypothesis from
    NoEquation148.separation directly from ordinary_limits μ, using the
    uniformly convergent shifted geometric series for (λ - x_k)⁻¹ on [0,1]. -/
namespace SampleWeak148
open InverseLimit148 BoundaryJet148 KernelJet148 Isotropic148
open Filter Finset
open scoped BigOperators Topology
noncomputable section

def rk (k : ℕ) : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2)

theorem rk_pos (k : ℕ) : 0 < rk k := by unfold rk; positivity

theorem rk_lt_one (k : ℕ) : rk k < 1 := by
  unfold rk
  rw [div_lt_one (by positivity)]
  linarith

def shiftGeo (k : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | d + 1, u => rk k + rk k * (1 - u) * shiftGeo k d u

theorem shift_scale (k : ℕ) (u : ℝ) :
    (u - x k) * rk k = 1 - rk k * (1 - u) := by
  unfold rk x
  have _ : (k : ℝ) + 1 ≠ 0 := by positivity
  have _ : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem shiftGeo_id (k d : ℕ) (u : ℝ) :
    (u - x k) * shiftGeo k d u = 1 - (rk k * (1 - u)) ^ d := by
  induction d with
  | zero => simp [shiftGeo]
  | succ d ih =>
    rw [shiftGeo, mul_add, shift_scale, pow_succ]
    calc
      1 - rk k * (1 - u) + (u - x k) * (rk k * (1 - u) * shiftGeo k d u)
          = 1 - rk k * (1 - u) + rk k * (1 - u) * ((u - x k) * shiftGeo k d u) := by ring
      _ = 1 - rk k * (1 - u) + rk k * (1 - u) * (1 - (rk k * (1 - u)) ^ d) := by rw [ih]
      _ = 1 - (rk k * (1 - u)) ^ d * (rk k * (1 - u)) := by ring

theorem shift_pos (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < u - x k := by
  unfold x
  have h2 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith [show -1 / ((k : ℝ) + 1) = -(1 / ((k : ℝ) + 1)) by ring]

theorem shift_inv_le (k : ℕ) {u : ℝ} (hu : 0 < u) :
    (u - x k)⁻¹ ≤ (k : ℝ) + 1 := by
  have hp : 0 < u - x k := shift_pos k hu
  have h1 : 1 / ((k : ℝ) + 1) ≤ u - x k := by
    unfold x
    have : -1 / ((k : ℝ) + 1) = -(1 / ((k : ℝ) + 1)) := by ring
    linarith
  rw [← one_div, div_le_iff hp]
  have h2 := (div_le_iff (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp h1
  linarith

theorem shift_pointwise (k d p : ℕ) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ ((u - x k)⁻¹) ^ (p + 1) - (shiftGeo k d u) ^ (p + 1) ∧
    ((u - x k)⁻¹) ^ (p + 1) - (shiftGeo k d u) ^ (p + 1) ≤
      ((p + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) ^ (p + 1) * (rk k) ^ d := by
  have hp : 0 < u - x k := shift_pos k hu
  have he : shiftGeo k d u = (u - x k)⁻¹ * (1 - (rk k * (1 - u)) ^ d) := by
    rw [← shiftGeo_id, ← mul_assoc, inv_mul_cancel hp.ne', one_mul]
  let z := (rk k * (1 - u)) ^ d
  have hbase_nn : 0 ≤ rk k * (1 - u) := mul_nonneg (rk_pos k).le (sub_nonneg.mpr hu1)
  have hbase_le : rk k * (1 - u) ≤ rk k :=
    mul_le_of_le_one_right (rk_pos k).le (by linarith)
  have hz_nn : 0 ≤ z := pow_nonneg hbase_nn _
  have hz_le_rk : z ≤ (rk k) ^ d := pow_le_pow_left hbase_nn hbase_le d
  have hz_le1 : z ≤ 1 := hz_le_rk.trans (pow_le_one d (rk_pos k).le (rk_lt_one k).le)
  rw [he, mul_pow, ← mul_one_sub]
  constructor
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one _ (sub_nonneg.mpr hz_le1) (by linarith)))
  · have h1 : 1 - (1 - z) ^ (p + 1) ≤ ((p + 1 : ℕ) : ℝ) * z :=
      one_minus_pow (p + 1) z hz_nn hz_le1
    have h2 : ((u - x k)⁻¹) ^ (p + 1) ≤ ((k : ℝ) + 1) ^ (p + 1) :=
      pow_le_pow_left (inv_nonneg.mpr hp.le) (shift_inv_le k hu) (p + 1)
    calc
      ((u - x k)⁻¹) ^ (p + 1) * (1 - (1 - z) ^ (p + 1))
          ≤ ((k : ℝ) + 1) ^ (p + 1) * (((p + 1 : ℕ) : ℝ) * z) :=
        mul_le_mul h2 h1 (sub_nonneg.mpr (pow_le_one _ (sub_nonneg.mpr hz_le1) (by linarith)))
          (by positivity)
      _ ≤ ((k : ℝ) + 1) ^ (p + 1) * (((p + 1 : ℕ) : ℝ) * (rk k) ^ d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_le_rk (by positivity)) (by positivity)
      _ = ((p + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) ^ (p + 1) * (rk k) ^ d := by ring

def invShift (s : Spectrum) (k p : ℕ) : ℝ :=
  avg s (fun u => ((u - x k)⁻¹) ^ (p + 1))

def shiftApprox (s : Spectrum) (k d p : ℕ) : ℝ :=
  avg s (fun u => (shiftGeo k d u) ^ (p + 1))

theorem shift_uniform_error (s : Spectrum) (k d p : ℕ) :
    0 ≤ invShift s k p - shiftApprox s k d p ∧
    invShift s k p - shiftApprox s k d p ≤
      ((p + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) ^ (p + 1) * (rk k) ^ d := by
  simp only [invShift, shiftApprox, avg, ← sum_sub_distrib, ← mul_sub]
  constructor
  · apply sum_nonneg
    intro i hi
    exact mul_nonneg (s.nonneg i hi) (shift_pointwise k d p (s.pos i hi) (s.unit i hi)).1
  · let C := ((p + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) ^ (p + 1) * (rk k) ^ d
    have hC : 0 ≤ C := by dsimp [C]; have := rk_pos k; positivity
    calc
      ∑ i ∈ s.atoms, s.wt i * (((s.val i - x k)⁻¹) ^ (p + 1) - (shiftGeo k d (s.val i)) ^ (p + 1))
          ≤ ∑ i ∈ s.atoms, s.wt i * C :=
        sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (shift_pointwise k d p (s.pos i hi) (s.unit i hi)).2 (s.nonneg i hi)
      _ = (∑ i ∈ s.atoms, s.wt i) * C := (sum_mul _ _ _).symm
      _ ≤ 1 * C := mul_le_mul_of_nonneg_right s.mass hC
      _ = C := one_mul C

theorem shiftGeo_good (μ : ℕ → Spectrum) (k d : ℕ) (f : ℝ → ℝ) (hf : Good μ f) :
    Good μ (fun u => shiftGeo k d u * f u) := by
  induction d with
  | zero =>
    intro m
    exact ⟨0, by simp [shiftGeo, avg]⟩
  | succ d ih =>
    intro m
    obtain ⟨a, ha⟩ := hf m
    obtain ⟨b, hb⟩ := ih m
    obtain ⟨c, hc⟩ := ih (m + 1)
    refine ⟨rk k * a + rk k * b - rk k * c, ?_⟩
    suffices he : (fun n => avg (μ n) (fun u => u ^ m * (shiftGeo k (d + 1) u * f u))) =
        (fun n => rk k * avg (μ n) (fun u => u ^ m * f u) +
          rk k * avg (μ n) (fun u => u ^ m * (shiftGeo k d u * f u)) -
          rk k * avg (μ n) (fun u => u ^ (m + 1) * (shiftGeo k d u * f u))) by
      rw [he]
      exact ((ha.const_mul (rk k)).add (hb.const_mul (rk k))).sub (hc.const_mul (rk k))
    funext n
    simp only [avg, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [shiftGeo, pow_succ]
    ring

theorem shiftApprox_limit (μ : ℕ → Spectrum) (h : ordinary_limits μ) (k d p : ℕ) :
    ∃ c : ℝ, Tendsto (fun l => shiftApprox (μ l) k d p) atTop (𝓝 c) := by
  have hg : ∀ m : ℕ, Good μ (fun u => (shiftGeo k d u) ^ m) := by
    intro m
    induction m with
    | zero =>
      intro j
      simpa [moment] using h j
    | succ m ih =>
      simp only [pow_succ']
      exact shiftGeo_good μ k d _ ih
  simpa [shiftApprox] using hg (p + 1) 0

theorem invShift_cauchy (μ : ℕ → Spectrum) (h : ordinary_limits μ) (k p : ℕ) :
    CauchySeq (fun l => invShift (μ l) k p) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let M : ℝ := ((p + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) ^ (p + 1)
  have hε3 : 0 < ε / 3 := by positivity
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (rk_pos k).le (rk_lt_one k)).const_mul M
  rw [mul_zero] at hpow
  obtain ⟨d, hd⟩ := (hpow.eventually (gt_mem_nhds hε3)).exists
  have err : ∀ l, dist (invShift (μ l) k p) (shiftApprox (μ l) k d p) < ε / 3 := by
    intro l
    obtain ⟨hnn, hle⟩ := shift_uniform_error (μ l) k d p
    rw [Real.dist_eq, abs_of_nonneg hnn]
    exact hle.trans_lt hd
  obtain ⟨c, hc⟩ := shiftApprox_limit μ h k d p
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε / 3) hε3
  refine ⟨N, fun m hm n hn => ?_⟩
  calc
    dist (invShift (μ m) k p) (invShift (μ n) k p)
        ≤ dist (invShift (μ m) k p) (shiftApprox (μ m) k d p) +
          dist (shiftApprox (μ m) k d p) (invShift (μ n) k p) := dist_triangle _ _ _
    _ ≤ dist (invShift (μ m) k p) (shiftApprox (μ m) k d p) +
        (dist (shiftApprox (μ m) k d p) (shiftApprox (μ n) k d p) +
         dist (shiftApprox (μ n) k d p) (invShift (μ n) k p)) :=
          add_le_add_left (dist_triangle _ _ _) _
    _ < ε := by
      rw [dist_comm (shiftApprox (μ n) k d p)]
      linarith [err m, err n, hN m hm n hn]

def rawObs (s : Spectrum) (k p : ℕ) : ℝ := (x k) ^ p * invShift s k p

theorem rawObs_limit (μ : ℕ → Spectrum) (h : ordinary_limits μ) (k p : ℕ) :
    ∃ c : ℝ, Tendsto (fun l => rawObs (μ l) k p) atTop (𝓝 c) := by
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (invShift_cauchy μ h k p)
  exact ⟨(x k) ^ p * c, hc.const_mul ((x k) ^ p)⟩

theorem obs_eq_liftOp (s : Spectrum) (r k p : ℕ) :
    avg s (fun u => u⁻¹ * liftOp (K (x k * u⁻¹) 0) r p) =
      liftOp (rawObs s k) r p := by
  induction r generalizing p with
  | zero =>
    unfold liftOp rawObs invShift avg
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hu : 0 < s.val i := s.pos i hi
    have hux : 0 < s.val i - x k := shift_pos k hu
    have h1 : 1 - x k * (s.val i)⁻¹ = (s.val i - x k) / s.val i := by
      field_simp [hu.ne']
    dsimp only
    rw [at_start, h1]
    have _ : s.val i ≠ 0 := hu.ne'
    have _ : s.val i - x k ≠ 0 := hux.ne'
    field_simp
    ring
  | succ r ih =>
    unfold liftOp
    rw [← ih p, ← ih (p + 1)]
    unfold avg
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring

theorem obs_converges (μ : ℕ → Spectrum) (h : ordinary_limits μ) (r k : ℕ) :
    ∃ c : ℝ, Tendsto (fun l => Isotropic148.obs (μ l) r 0 k) atTop (𝓝 c) := by
  have hlim : ∀ r p, ∃ c : ℝ, Tendsto (fun l => liftOp (rawObs (μ l) k) r p) atTop (𝓝 c) := by
    intro r
    induction r with
    | zero => exact fun p => rawObs_limit μ h k p
    | succ r ih =>
      intro p
      obtain ⟨a, ha⟩ := ih p
      obtain ⟨b, hb⟩ := ih (p + 1)
      refine ⟨(p : ℝ) * a + ((p : ℝ) + 1) * b, ?_⟩
      exact (ha.const_mul (p : ℝ)).add (hb.const_mul ((p : ℝ) + 1))
  obtain ⟨c, hc⟩ := hlim r 0
  refine ⟨c, hc.congr fun l => ?_⟩
  unfold Isotropic148.obs KernelJet148.tail
  simpa only [pow_zero, one_mul] using (obs_eq_liftOp (μ l) r k 0).symm

/-- Upgrade of NoEquation148.separation: negative-axis sampling limits
    are constructed automatically from ordinary_limits μ. -/
theorem separation_auto_samples {I : Type*} [Fintype I] [DecidableEq I]
    (t P R : ℝ) (ht : 0 < t) (lt : t < 1) (hP : 0 < P) (hR : 0 < R)
    (μ : ℕ → Spectrum) (limits : ordinary_limits μ)
    (up : ∀ m : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ l ≥ N, invMoment (μ l) (2 * m) ≤ C)
    (low : ∀ m ≥ 3, ∀ᶠ l in atTop,
      Nonempty (Witness148.Board t P R (invMoment (μ l) (2 * m)) m))
    (r : I → ℕ) (distinct : Function.Injective r) :
    ∃ (norm : ℝ) (g : I → DataSeq), 0 < norm ∧
      Tendsto (fun l => invMoment (μ l) 1) atTop (𝓝 norm) ∧
      (∀ i k, Tendsto (fun l => Isotropic148.obs (μ l) (r i) 0 k) atTop (𝓝 (g i k))) ∧
      ∀ p : MovingPole148.Expr Series I, NoEquation148.ordinary p →
        (∃ w : I → Series, MovingPole148.ev w p ≠ 0) →
        ∃ k, BoundaryJet148.value NoEquation148.read (fun i k => g i k / norm) p k ≠ 0 := by
  choose g hg using fun i k => obs_converges μ limits (r i) k
  obtain ⟨norm, hpos, hnorm, hsep⟩ :=
    NoEquation148.separation t P R ht lt hP hR μ limits up low r distinct g hg
  exact ⟨norm, g, hpos, hnorm, hg, hsep⟩

#print axioms obs_converges
#print axioms separation_auto_samples
end
end SampleWeak148
