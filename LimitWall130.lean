import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace LimitWall130
open scoped BigOperators
open Filter
variable {K : Type*} [NormedField K] [CompleteSpace K]

def Budget (a : Nat → K) (r b : ℝ) :=
  ∀ N, ∑ k ∈ Finset.range N, ‖a k‖*r^k ≤ b

def Stable (A : Nat → Nat → K) (a : Nat → K) :=
  ∀ k, ∃ L, ∀ l, L≤l → A l k=a k

theorem common_prefix {A : Nat → Nat → K} {a : Nat → K} (h : Stable A a) (N : Nat) :
    ∃ L,∀ l,L≤l → ∀ k,k<N → A l k=a k := by
  induction N with
  | zero => exact ⟨0,fun _ _ _ hk => by omega⟩
  | succ n ih =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨M,hM⟩ := h n
    refine ⟨max L M,fun l hl k hk => ?_⟩
    by_cases e : k=n
    · subst k; exact hM _ (le_trans (le_max_right _ _) hl)
    · exact hL _ ((le_max_left _ _).trans hl) _ (by omega)

theorem budget_limit {A : Nat → Nat → K} {a : Nat → K} {r b : ℝ}
    (h : Stable A a) (bound : ∀ l,Budget (A l) r b) : Budget a r b := by
  intro N
  obtain ⟨L,eqn⟩ := common_prefix h N
  calc
    _ = ∑ k ∈ Finset.range N, ‖A L k‖*r^k := Finset.sum_congr rfl
      (fun k hk => by rw [eqn L le_rfl k (Finset.mem_range.mp hk)])
    _ ≤ b := bound L N

theorem absolute {a : Nat → K} {r b : ℝ} (_hr : 0<r) (h : Budget a r b)
    (z : K) (hz : ‖z‖≤r) : Summable (fun k => ‖a k*z^k‖) := by
  apply summable_of_sum_range_le (fun _ => norm_nonneg _) (c:=b)
  intro N
  apply le_trans (Finset.sum_le_sum (s:=Finset.range N) (g:=fun k => ‖a k‖*r^k) _) (h N)
  intro k _
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left (norm_nonneg _) hz k) (norm_nonneg _)

theorem remainder {a : Nat → K} {r b : ℝ} (hr : 0<r) (h : Budget a r b)
    (z : K) (hz : ‖z‖≤r) (N : Nat) :
    ‖(∑' k : Nat, a k*z^k) - ∑ k ∈ Finset.range N,a k*z^k‖ ≤ (‖z‖/r)^N*b := by
  let w := ‖z‖/r
  have w0 : 0≤w := div_nonneg (norm_nonneg _) hr.le
  have w1 : w≤1 := (div_le_one hr).2 hz
  have up (k : Nat) : 0≤‖a k‖*r^k := mul_nonneg (norm_nonneg _) (pow_nonneg hr.le k)
  have cap := summable_of_sum_range_le up h
  have cap' := Real.tsum_le_of_sum_range_le up h
  have tail := (summable_nat_add_iff (f:=fun k => ‖a k‖*r^k) N).2 cap
  have tcap : (∑' k : Nat,‖a (k+N)‖*r^(k+N)) ≤ b := by
    have eq:=sum_add_tsum_nat_add N cap
    linarith only [eq,cap',Finset.sum_nonneg (s:=Finset.range N) (fun k _ => up k)]
  have fact (k : Nat) : ‖a (k+N)*z^(k+N)‖ ≤ w^N*(‖a (k+N)‖*r^(k+N)) := by
    have id : ‖z‖=w*r := by dsimp [w]; field_simp
    rw [norm_mul,norm_pow,id,mul_pow,pow_add w k N]
    calc
      _ = w^k * (w^N * (‖a (k+N)‖*r^(k+N))) := by ring
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_right (pow_le_one k w0 w1)
          (mul_nonneg (pow_nonneg w0 _) (up _))
  have hab := absolute hr h z hz
  have htail := (summable_nat_add_iff (f:=fun k => ‖a k*z^k‖) N).2 hab
  have bound := tsum_le_tsum fact htail (tail.mul_left (w^N))
  rw [tsum_mul_left] at bound
  have eq:=sum_add_tsum_nat_add N hab.of_norm
  rw [← eq,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm htail).trans
    (bound.trans (mul_le_mul_of_nonneg_left tcap (pow_nonneg w0 _)))

theorem compare {a d : Nat → K} {r b : ℝ} (hr : 0<r)
    (ha : Budget a r b) (hd : Budget d r b) (z : K) (hz : ‖z‖≤r) (N : Nat)
    (eqn : ∀ k,k<N → a k=d k) :
    ‖(∑' k : Nat,a k*z^k)-(∑' k : Nat,d k*z^k)‖ ≤ 2*((‖z‖/r)^N*b) := by
  have same : (∑ k ∈ Finset.range N,a k*z^k) = ∑ k ∈ Finset.range N,d k*z^k :=
    Finset.sum_congr rfl (fun k hk => by rw [eqn k (Finset.mem_range.mp hk)])
  have x := remainder hr ha z hz N
  rw [same] at x
  have y := remainder hr hd z hz N
  calc
    _ ≤ ‖(∑' k : Nat,a k*z^k)-(∑ k ∈ Finset.range N,d k*z^k)‖ + ‖(∑ k ∈ Finset.range N,d k*z^k)-(∑' k : Nat,d k*z^k)‖ := by simpa only [dist_eq_norm] using dist_triangle (∑' k : Nat,a k*z^k) (∑ k ∈ Finset.range N,d k*z^k) (∑' k : Nat,d k*z^k)
    _ ≤ _ := by rw [norm_sub_rev (∑ k ∈ Finset.range N,d k*z^k) (∑' k : Nat,d k*z^k)]; linarith only [x,y]

theorem disk_estimate {A : Nat → Nat → K} {a : Nat → K} {r b s : ℝ}
    (hr : 0<r) (hs : s≤r) (st : Stable A a) (bound : ∀ l,Budget (A l) r b) (N : Nat) :
    ∃ L,∀ l,L≤l → ∀ z : K,‖z‖≤s →
      ‖(∑' k : Nat,A l k*z^k)-(∑' k : Nat,a k*z^k)‖ ≤ 2*b*(s/r)^N := by
  have hb : 0≤b := by simpa using bound 0 0
  obtain ⟨L,hL⟩ := common_prefix st N
  refine ⟨L,fun l hl z hz => ?_⟩
  have q := compare hr (bound l) (budget_limit st bound) z (hz.trans hs) N (hL l hl)
  have m := pow_le_pow_left (div_nonneg (norm_nonneg z) hr.le) (div_le_div_of_nonneg_right hz hr.le) N
  exact q.trans (by linarith only [mul_le_mul_of_nonneg_right m hb])

theorem limit_value {A : Nat → Nat → K} {a : Nat → K} {r b : ℝ} (hr : 0<r)
    (st : Stable A a) (bound : ∀ l,Budget (A l) r b) (z : K) (hz : ‖z‖<r) :
    Tendsto (fun l => ∑' k : Nat,A l k*z^k) atTop (nhds (∑' k : Nat,a k*z^k)) := by
  apply Metric.tendsto_atTop.mpr
  intro eps he
  have vanish := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg z) hr.le) ((div_lt_one hr).2 hz)).const_mul (2*b)
  rw [mul_zero] at vanish
  obtain ⟨N,hN⟩ := (vanish.eventually (gt_mem_nhds he)).exists
  obtain ⟨L,hL⟩ := disk_estimate hr hz.le st bound N
  exact ⟨L,fun l hl => by rw [dist_eq_norm]; exact (hL l hl z le_rfl).trans_lt hN⟩

theorem physical_value {A : Nat → Nat → K} {a : Nat → K} {r b : ℝ} (hr : 0<r)
    (st : Stable A a) (bound : ∀ l,Budget (A l) r b) (z v : K) (hz : ‖z‖<r)
    (physical : Tendsto (fun l => ∑' k : Nat,A l k*z^k) atTop (nhds v)) :
    v=∑' k : Nat,a k*z^k := tendsto_nhds_unique physical (limit_value hr st bound z hz)
end LimitWall130




