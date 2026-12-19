import Regular228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem factorLimit : Tendsto thresholdFactor atTop (𝓝 1) := by
  have h : Tendsto (fun n:ℕ=>1/√((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,
      sqrt_div (zero_le_one : (0:ℝ)≤1),sqrt_one,sqrt_zero]
      using (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).sqrt
  simpa only [sub_zero,sqrt_one] using (h.const_sub 1).sqrt

theorem thresholdLimit (Kc:ℝ) (K:ℕ→ℝ) (hc:0<Kc) (a:sharp Kc) (b:regularBelow Kc)
    (e:∀N,0<N→isThreshold N (K N)) : Tendsto K atTop (𝓝 Kc) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro d hd
    obtain ⟨B,hB⟩ := belowFromRegular Kc b (max d 0) (le_max_right _ _) (max_lt hd hc)
    have t : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [t.eventually (eventually_gt_atTop (B^4)),eventually_gt_atTop (0:ℕ)]
      with n hn pn
    by_contra! h
    have f := e n pn
    have w : 0≤window (K n) n := sum_nonneg (fun i _=>(momentIcc _ f.1 i).1)
    have z := pow_le_pow_left w (hB _ ⟨f.1,h.trans (le_max_left _ _)⟩ n) 4
    rw [f.2] at z
    change B^4<(n:ℝ) at hn
    linarith only [z,hn]
  · intro d hd
    have t := factorLimit.const_mul d
    rw [mul_one] at t
    filter_upwards [t.eventually (lt_mem_nhds hd),eventually_gt_atTop (0:ℕ)] with n hn pn
    have f := e n pn
    have z := criticalBound _ _ n f.1 hc pn a f.2.le
    exact lt_of_mul_lt_mul_right (z.trans_lt hn) (factorPos n pn).le

theorem upperTemp (K Kc:ℝ) (N:ℕ) (hc:0<Kc) (hn:0<N) (a:sharp Kc) (e:isThreshold N K) :
    1/Kc≤1/(K*thresholdFactor N) :=
  one_div_le_one_div_of_le (mul_pos (thresholdPos _ hn K e) (factorPos _ hn))
    (criticalBound K Kc N e.1 hc hn a e.2.le)

theorem upperLimit (Kc:ℝ) (K:ℕ→ℝ) (hc:0<Kc) (a:sharp Kc) (b:regularBelow Kc)
    (e:∀N,0<N→isThreshold N (K N)) :
    Tendsto (fun N=>1/(K N*thresholdFactor N)) atTop (𝓝 (1/Kc)) := by
  have t := (thresholdLimit Kc K hc a b e).mul factorLimit
  rw [mul_one] at t
  exact tendsto_const_nhds.div t hc.ne'

#print axioms factorLimit
#print axioms thresholdLimit
#print axioms upperTemp
#print axioms upperLimit

end Audit228
end
