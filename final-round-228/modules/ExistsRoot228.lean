import Critical228
import Mathlib.Topology.Order.IntermediateValue
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem windowPoly (K:ℝ) (N:ℕ) :
    window K N = 1 + 2*∑k∈range N,((1-exp (-4*K))/4)^(k+1)*fromZ (exp (-4*K)) (pal (k+1)) := by
  rw [window,sum_range_succ',momentZero,add_comm,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  have e : exp (-4*K)=(exp (-2*K))^2 := by rw [sq,←exp_add]; congr 1; ring
  rw [e,physicalMom,palPhysical _ _ (Nat.succ_pos _),mul_assoc]

theorem windowZero (N:ℕ) : window 0 N=1 := by
  simp [windowPoly,zero_pow (Nat.succ_ne_zero _)]

theorem windowContinuous (N:ℕ) : Continuous (fun K=>window K N) := by
  simp_rw [windowPoly]
  have t : Continuous (fun K:ℝ=>exp (-4*K)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  apply continuous_const.add
  apply continuous_const.mul
  apply continuous_finset_sum
  intro k _
  exact (((continuous_const.sub t).div_const 4).pow _).mul ((zContinuous _).comp t)

theorem thresholdPos (N:ℕ) (hn:0<N) (K:ℝ) (h:isThreshold N K) : 0<K := by
  rcases h.1.eq_or_lt with z|a
  · have b : 0<(N:ℝ) := by exact_mod_cast hn
    have c := h.2
    rw [←z,windowZero,one_pow] at c
    linarith only [b,c]
  exact a

theorem existsThreshold (Kc:ℝ) (N:ℕ) (hc:0<Kc) (hn:0<N) (sh:sharp Kc) :
    ∃K:ℝ,isThreshold N K := by
  let b := (Kc+1)/thresholdFactor N
  have t := factorPos N hn
  have pb : 0<b := div_pos (by positivity) t
  have h : (N:ℝ)+1≤window b N^4 := by
    by_contra! g
    have q := criticalBound b Kc N pb.le hc hn sh g.le
    rw [show b*thresholdFactor N=Kc+1 from div_mul_cancel₀ _ t.ne'] at q
    linarith only [q]
  have a : window 0 N^4≤(N:ℝ)+1 := by
    rw [windowZero,one_pow]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨K,hk,e⟩ := intermediate_value_Icc pb.le
    ((windowContinuous N).pow 4).continuousOn (show (N:ℝ)+1∈Set.Icc _ _ from ⟨a,h⟩)
  exact ⟨K,hk.1,e⟩

theorem existsLeastThreshold (Kc:ℝ) (N:ℕ) (hc:0<Kc) (hn:0<N) (sh:sharp Kc) :
    ∃K:ℝ,IsLeast {K:ℝ | isThreshold N K} K := by
  have c : IsClosed {K:ℝ | isThreshold N K} :=
    (isClosed_le continuous_const continuous_id').inter
      (isClosed_eq ((windowContinuous N).pow 4) continuous_const)
  exact ⟨_,c.isLeast_csInf (existsThreshold Kc N hc hn sh) ⟨0,fun _ h=>h.1⟩⟩

#print axioms windowPoly
#print axioms windowZero
#print axioms windowContinuous
#print axioms thresholdPos
#print axioms existsThreshold
#print axioms existsLeastThreshold

end Audit228
end
