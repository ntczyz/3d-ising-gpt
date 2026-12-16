import Boundary196
/-! From an arbitrarily small quadratic singular majorant on Cauchy
circles to ordinary summation at the physical endpoint. -/
namespace Cauchy196
open Abel196 Filter
open scoped BigOperators Topology
noncomputable section

def rho (n : ℕ) : ℝ := 1-1/(2*(n:ℝ))
def Control (c : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ M : ℝ, ∀ n : ℕ, 2≤n →
    (n:ℝ)*((n:ℝ)-1)*|c n| *(rho n)^(n-2)≤M+ε/(1-rho n^2)

theorem circle (n : ℕ) (h : 2≤n) :
    1/2≤(rho n)^(n-2) ∧ 1/(2*(n:ℝ))≤1-rho n^2 := by
  have hn : (2:ℝ)≤n := by exact_mod_cast h
  have hp : 0≤rho n := by
    rw [rho,sub_nonneg,div_le_iff (by positivity)]
    linarith
  have hr : rho n≤1 := sub_le_self _ (by positivity)
  have e : 1-rho n=1/(2*(n:ℝ)) := by unfold rho; ring
  constructor
  · have w := weight (rho n) hp hr (n-2)
    rw [e] at w
    have z : ((n-2:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n 2
    have u := mul_le_mul_of_nonneg_right z (show 0≤1/(2*(n:ℝ)) by positivity)
    have f : (n:ℝ)*(1/(2*(n:ℝ)))=1/2 := by field_simp; ring
    linarith only [f,u,(le_abs_self _).trans w]
  · rw [←e,sq]
    exact sub_le_sub_left (mul_le_of_le_one_right hp hr) _

theorem estimate (c : ℕ → ℝ) (ε M : ℝ) (he : 0<ε) (n : ℕ) (h : 2≤n)
    (q : (n:ℝ)*((n:ℝ)-1)*|c n| *(rho n)^(n-2)≤M+ε/(1-rho n^2)) :
    (n:ℝ)*|c n|≤4*M/n+8*ε := by
  obtain ⟨a,b⟩ := circle n h
  have hn : (2:ℝ)≤n := by exact_mod_cast h
  have p : 0<(n:ℝ) := by linarith
  have P : 0≤(n:ℝ)-1 := by linarith
  have g := div_le_div_of_nonneg_left he.le (by positivity) b
  rw [one_div,div_inv_eq_mul] at g
  have aux : (n:ℝ)/4 ≤ (n-1:ℝ)*(rho n)^(n-2) :=
    le_trans (by linarith : (n:ℝ)/4 ≤ (n-1:ℝ)*(1/2)) (mul_le_mul_of_nonneg_left a P)
  have mul := mul_le_mul_of_nonneg_left aux (show 0≤(n:ℝ)*|c n| by positivity)
  rw [←sub_le_iff_le_add,le_div_iff p]
  linarith only [q,g,mul]

theorem endpoint (c : ℕ → ℝ) (ctrl : Control c) :
    Tendsto (fun n : ℕ => (n:ℝ)*|c n|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ d
  have h : 0<δ/16 := by positivity
  obtain ⟨M,b⟩ := ctrl (δ/16) h
  have t : Tendsto (fun n : ℕ => 4*M/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp t (δ/2) (by positivity)
  refine ⟨max 2 N,fun n hn => ?_⟩
  have v := hN n (by omega)
  rw [Real.dist_eq,sub_zero] at v
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤(n:ℝ)*|c n| by positivity)]
  have w : 2≤n := by omega
  linarith only [estimate c _ M h n w (b n w),(le_abs_self _).trans_lt v]

theorem combine (a v : ℕ → ℝ) (L : ℝ)
    (radial : Tendsto v atTop (𝓝 L))
    (eq : ∀ N,HasSum (fun k => a k*(rad N)^k) (v N)) (ctrl : Control a) :
    Tendsto (cut a) atTop (𝓝 L) :=
  Boundary196.ordinary a v L radial eq (endpoint a ctrl)

#print axioms circle
#print axioms estimate
#print axioms endpoint
#print axioms combine
end
end Cauchy196
