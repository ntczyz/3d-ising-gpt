import Result214
namespace Pinned215
open Kernel202 Boundary214 Filter Finset
open scoped Topology
noncomputable section

theorem realises_of_matches (u : ℕ → ℝ) (M : ℝ → ℝ)
    (h : ∀ L : ℕ, ∃ s : Roots,s.Match u L)
    (m : ∀ r : ℝ,0<r → r<1 → HasSum (fun n => u (n+1)*r^(n+1)) ((1-M r)/2)) :
    realises u M := by
  intro L r hr hu d hd
  have h1 := (m r hr hu).tendsto_sum_nat
  have h2 : Tendsto (fun n : ℕ => r^(n+1)/(1-r)) atTop (𝓝 0) := by
    have f := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hu).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using f.div_const (1-r)
  obtain ⟨n,hn,hn1,hn2⟩ := ((eventually_ge_atTop L).and
    (((Metric.tendsto_nhds.mp h1) (d/4) (by positivity)).and
       (h2.eventually (gt_mem_nhds (show 0<d/4 by positivity))))).exists
  obtain ⟨s,e⟩ := h n
  refine ⟨s,(fun i hi he => e i hi (le_trans he hn)),?_⟩
  rw [Real.dist_eq] at hn1
  have y := partialRoots s u r hr hu n e
  change r^(n+1)/(1-r)<d/4 at hn2
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp y,abs_lt.mp hn1,hn2]

def estimate (u : ℕ → ℝ) (n : ℕ) :=
  ordered (upper u n) (upper u (2*n)) (mass n) (mass (2*n))

theorem upperCongr (u v : ℕ → ℝ) (n : ℕ) (h : ∀ i : ℕ, 1≤i → i<n → u i=v i) :
    upper u n = upper v n := by
  rw [upper,upper]
  congr 1
  apply sum_congr rfl
  intro i hi
  have t := mem_range.mp hi
  by_cases a : i+1=n
  · subst n
    simp [weight]
  · rw [h (i+1) (by omega) (by omega)]

theorem estimateCongr (u v : ℕ → ℝ) (n : ℕ) (h : ∀ i : ℕ, 1≤i → i<2*n → u i=v i) :
    estimate u n = estimate v n := by
  rw [estimate,estimate,upperCongr _ v n (fun i hi hj => h i hi (by omega)),
    upperCongr _ _ _ h]

theorem transferPinned {X K : Type*} (u : X → ℕ → ℝ) (M : X → ℝ → ℝ) (m : X → ℝ)
    (r : ∀ x,realises (u x) (M x)) (p : ∀ x y,0<y → y<1 → M x y ≤ 1)
    (b : X → K) (F : K → ℝ → ℝ) (f : K → ℝ)
    (h : ∀ x y,0<y → y<1 → 0≤M x y-m x ∧ M x y-m x ≤ F (b x) y-f (b x))
    (e : ∀ d : ℝ, 0<d → ∃ a : ℝ, a<1 ∧ ∀ x y,a<y → y<1 → |F x y-f x|≤ d)
    (ε : ℝ) (l : 0<ε) : ∀ᶠ N in atTop, ∀ x, |estimate (u x) N-m x| ≤ ε := by
  have z : ∀ d : ℝ, 0<d → ∃ a : ℝ, a<1 ∧ ∀ x y,a<y → y<1 → |M x y-m x| ≤ d := by
    intro d hd
    obtain ⟨a,ha,lim⟩ := e d hd
    refine ⟨max 0 a,max_lt (by norm_num) ha,?_⟩
    intro x y hy ht
    obtain ⟨y0,ya⟩ := max_lt_iff.mp hy
    obtain ⟨j,k⟩ := h x y y0 ht
    rw [abs_of_nonneg j]
    exact k.trans ((le_abs_self _).trans (lim (b x) y ya ht))
  obtain ⟨_,_,q⟩ := polynomial_solution u M m r p z
  filter_upwards [q ε l] with n hn x
  exact (hn x).2

#print axioms realises_of_matches
#print axioms upperCongr
#print axioms estimateCongr
#print axioms transferPinned
end
end Pinned215
