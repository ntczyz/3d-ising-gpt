import Mag228
import Mathlib.Analysis.Convex.Deriv
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem cumulantConvex {I:Type} [Fintype I] [Nonempty I] (A B:I→ℝ) :
    ConvexOn ℝ Set.univ (fun h=>log (∑i,exp (A i+h*B i))) := by
  let Z (h:ℝ) := ∑i,exp (A i+h*B i)
  have p (h:ℝ) : 0<Z h := sum_pos (fun i _=>exp_pos _) univ_nonempty
  have t (h:ℝ) : (∑i,exp (A i+h*B i-log (Z h)))=1 := by
    simp only [exp_sub,exp_log (p h),←sum_div]
    exact div_self (p h).ne'
  change ConvexOn ℝ Set.univ (fun h=>log (Z h))
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb e
  simp only [smul_eq_mul]
  apply (Real.log_le_iff_le_exp (p _)).mpr
  apply (div_le_one (exp_pos _)).mp
  have q (i:I) := convexOn_exp.2
    (Set.mem_univ (A i+x*B i-log (Z x))) (Set.mem_univ (A i+y*B i-log (Z y))) ha hb e
  change (∑i,exp (A i+(a*x+b*y)*B i)) / _ ≤ _
  rw [sum_div]
  calc
    _ ≤ ∑i,(a*exp (A i+x*B i-log (Z x))+b*exp (A i+y*B i-log (Z y))) := by
      apply sum_le_sum
      intro i _
      rw [←exp_sub,show A i+(a*x+b*y)*B i-(a*log (Z x)+b*log (Z y))=
        a*(A i+x*B i-log (Z x))+b*(A i+y*B i-log (Z y)) by
        linarith only [congrArg (fun u:ℝ=>u*A i) e]]
      exact q i
    _ = 1 := by rw [sum_add_distrib,←mul_sum,←mul_sum,t,t,mul_one,mul_one,e]

theorem physicalConvex (L:ℕ) [NeZero L] (K:ℝ) :
    ConvexOn ℝ Set.univ (fun h=>log (cubicZ L K h)) :=
  cumulantConvex (fun S:Finset (Tor L)=>K*(3*(Fintype.card (Tor L):ℝ)-2*edges L S))
    (fun S=>(Fintype.card (Tor L):ℝ)-2*S.card)

theorem convexPressure (K:ℝ) (k:0≤K) : ConvexOn ℝ Set.univ (pressure K) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb e
  simp only [smul_eq_mul]
  apply le_of_tendsto_of_tendsto (pressureLimit K _ k)
    (((pressureLimit K x k).const_mul a).add ((pressureLimit K y k).const_mul b))
  filter_upwards with L
  have h := (physicalConvex (L+3) K).2 hx hy ha hb e
  simp only [smul_eq_mul] at h
  simp only [←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

#print axioms cumulantConvex
#print axioms physicalConvex
#print axioms convexPressure

end Audit228
end
