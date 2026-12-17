import Cost225
set_option autoImplicit false
namespace Infra226
open Filter Real
open scoped Topology

theorem euler (x : ℝ) :
    Tendsto (fun n:ℕ=>(1+x/n)^n) atTop (𝓝 (exp x)) := by
  have a : Tendsto (fun n:ℕ=>1+x/(n:ℝ)) atTop (𝓝 (1:ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).add
        ((tendsto_const_nhds (x:=x)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have b : Tendsto (fun n:ℕ=>exp (x/(1+x/n))) atTop (𝓝 (exp x)) := by
    simpa only [div_one] using ((tendsto_const_nhds (x:=x)).div a one_ne_zero).rexp
  have h : ∀ᶠ n:ℕ in atTop, exp (x/(1+x/n))≤(1+x/n)^n ∧ (1+x/n)^n≤exp x := by
    filter_upwards [a.eventually (lt_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℕ)] with n u v
    have g : 0 < 1+x/(n:ℝ) := u
    have p : 0 < (n:ℝ) := by exact_mod_cast v
    have i : (n:ℝ)*(1+x/n-1)=x := by
      rw [add_sub_cancel_left,mul_div_cancel₀ _ p.ne']
    have y : (1+x/(n:ℝ))^n = exp (n*log (1+x/(n:ℝ))) := by
      rw [exp_nat_mul,exp_log g]
    rw [y,exp_le_exp,exp_le_exp,div_le_iff g]
    constructor
    · linarith only [i,mul_le_mul_of_nonneg_left (Certificate225.logLower _ g) p.le]
    · exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos g) p.le).trans i.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' b tendsto_const_nhds
    (h.mono (fun _ t=>t.1)) (h.mono (fun _ t=>t.2))

#print axioms euler
end Infra226
