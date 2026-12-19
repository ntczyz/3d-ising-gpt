import Convex228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

def zeroFieldRight (K:ℝ) := sInf (deriv (pressure K) '' Set.Ioi 0)

theorem derivNonneg (K h:ℝ) (hk:0≤K) (hh:0<h) : 0≤deriv (pressure K) h := by
  rw [(pressureDerivative K h hk hh).deriv,tanh_eq_sinh_div_cosh]
  exact mul_nonneg (div_nonneg (sinh_pos_iff.mpr hh).le (cosh_pos _).le)
    (tsum_nonneg (fun i=>mul_nonneg (momentIcc _ hk i).1 (pow_nonneg (waveRange _).1 _)))

theorem zeroFieldBounds (K:ℝ) (hk:0≤K) :
    0≤zeroFieldRight K ∧ ∀h:ℝ,0<h→zeroFieldRight K ≤ deriv (pressure K) h := by
  have n : (deriv (pressure K) '' Set.Ioi 0).Nonempty := ⟨_,1,(zero_lt_one : (0:ℝ)<1),rfl⟩
  have t : 0∈lowerBounds (deriv (pressure K) '' Set.Ioi 0) := by
    rintro _ ⟨h,hh,rfl⟩
    exact derivNonneg _ _ hk hh
  exact ⟨le_csInf n t,fun h hh=>csInf_le ⟨0,t⟩ ⟨h,hh,rfl⟩⟩

/-- Spontaneous magnetization is the right limit of the infinite-volume
    pressure derivative, with volume taken to infinity before field to zero. -/
theorem zeroFieldLimit (K:ℝ) (hk:0≤K) :
    Tendsto (deriv (pressure K)) (𝓝[>] 0) (𝓝 (zeroFieldRight K)) := by
  have c := (convexPressure K hk).subset (Set.subset_univ (Set.Ioi 0)) (convex_Ioi 0)
  have a := c.monotoneOn_deriv (fun h hh=>(pressureDerivative K h hk hh).differentiableAt)
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact hb.trans_le ((zeroFieldBounds K hk).2 h hh)
  · intro b hb
    have n : (deriv (pressure K) '' Set.Ioi 0).Nonempty := ⟨_,1,(zero_lt_one : (0:ℝ)<1),rfl⟩
    obtain ⟨_,⟨h,hh,rfl⟩,l⟩ := exists_lt_of_csInf_lt n hb
    filter_upwards [Ioo_mem_nhdsWithin_Ioi (show (0:ℝ)∈Set.Ico 0 h from ⟨le_rfl,hh⟩)]
      with x hx
    exact (a hx.1 hh hx.2.le).trans_lt l

theorem tunable (u:ℝ) (hu:u∈Set.Ioo 0 1) :
    ∃h:ℝ,0<h ∧ tanh h=u ∧ 1/cosh h^2=1-u^2 := by
  have a : 0<1+u := by linarith only [hu.1]
  have p : 0<fug u := div_pos (sub_pos.mpr hu.2) a
  have t : fug u<1 := (div_lt_one a).mpr (by linarith only [hu.1])
  let h := -(log (fug u))/2
  have hh : 0<h := div_pos (neg_pos.mpr (log_neg p t)) (by norm_num)
  have b : exp (-2*h)=fug u := by
    rw [show -2*h=log (fug u) by dsimp [h];ring,exp_log p]
  have w := (realChange h).1
  rw [abs_of_pos hh,b,fugInv u ⟨hu.1.le,hu.2.le⟩] at w
  refine ⟨h,hh,?_,w.symm⟩
  rw [tanh_eq_sinh_div_cosh]
  have e : (sinh h/cosh h)^2=u^2 := by
    have ch := cosh_pos h
    rw [eq_div_iff (by positivity)] at w
    rw [div_pow,div_eq_iff (by positivity)]
    linarith only [w,cosh_sq_sub_sinh_sq h]
  have p' : 0<sinh h/cosh h+u :=
    add_pos (div_pos (sinh_pos_iff.mpr hh) (cosh_pos h)) hu.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show (sinh h/cosh h-u)*(sinh h/cosh h+u)=0 by linarith only [e])).resolve_right p'.ne')

theorem signalBound (K u:ℝ) (hk:0≤K) (hu:u∈Set.Ioo 0 1) :
    zeroFieldRight K≤u*magneticSeries (physicalMom K) (1-u^2) := by
  obtain ⟨h,a,b,c⟩ := tunable _ hu
  have t := (zeroFieldBounds K hk).2 h a
  rw [(pressureDerivative K h hk a).deriv,b,c] at t
  exact t

#print axioms derivNonneg
#print axioms zeroFieldBounds
#print axioms zeroFieldLimit
#print axioms tunable
#print axioms signalBound

end Audit228
end
