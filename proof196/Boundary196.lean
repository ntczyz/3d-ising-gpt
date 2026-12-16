import Abel196
namespace Boundary196
open Filter Finset Abel196
open scoped BigOperators Topology
noncomputable section

theorem compare (a : ℕ → ℝ) (N m : ℕ) (hm : m≤N+1)
    (ε : ℝ) (p : 0≤ε) (bound : ∀ k≥m,(k:ℝ)*|a k|≤ε)
    (v : ℝ) (eq : HasSum (fun k => a k*(rad N)^k) v) :
    |cut a N-v| ≤ cost a m/(N+1:ℝ)+2*ε := by
  let u := cut (fun k => a k*(rad N)^k) N
  calc
    _ ≤ |cut a N-u|+|u-v| := abs_sub_le _ _ _
    _ ≤ (cost a m/(N+1:ℝ)+ε)+ε := by
      rw [abs_sub_comm u v]
      exact add_le_add ((head a N).trans (early a N m hm ε p bound))
        (late a N ε p (fun k hk => bound k (hm.trans hk)) v eq)
    _ = _ := by ring

theorem ordinary (a v : ℕ → ℝ) (L : ℝ)
    (radial : Tendsto v atTop (𝓝 L))
    (eq : ∀ N, HasSum (fun k => a k*(rad N)^k) (v N))
    (small : Tendsto (fun k : ℕ => (k:ℝ)*|a k|) atTop (𝓝 0)) :
    Tendsto (cut a) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε ep
  have pe : 0<ε/5 := by positivity
  obtain ⟨m,hm⟩ := Metric.tendsto_atTop.mp small (ε/5) pe
  have B (k : ℕ) (hk : m≤k) : (k:ℝ)*|a k| ≤ ε/5 := by
    have t := hm k hk
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤(k:ℝ)*|a k| by positivity)] at t
    exact t.le
  have H : Tendsto (fun N : ℕ => cost a m/(N+1:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,div_eq_mul_inv,mul_zero,one_mul] using
      (tendsto_const_nhds (x:=cost a m)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp H (ε/5) pe
  obtain ⟨l,hl⟩ := Metric.tendsto_atTop.mp radial (ε/5) pe
  refine ⟨max m (max n l),fun N hN => ?_⟩
  have h1 := hn N (by omega)
  have h2 := hl N (by omega)
  rw [Real.dist_eq,sub_zero] at h1
  rw [Real.dist_eq] at h2 ⊢
  have h3 := compare a N m (by omega) (ε/5) pe.le B (v N) (eq N)
  linarith only [abs_sub_le (cut a N) (v N) L,h3,h2,
    (le_abs_self _).trans_lt h1,ep]

#print axioms compare
#print axioms ordinary
end
end Boundary196
