import Ordered228
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem magSlope (m:ℕ→ℝ) (hm:∀ k,m k∈Set.Icc 0 1) (bm:bounded m)
    (w:ℝ) (hw:w∈Set.Ioo 0 1) :
    HasDerivAt (fun t=>∑' k,term m t k) (∑' k,m (k+1)*w^k/2) w := by
  let r := (1+w)/2
  have hr : 0<r := by dsimp [r];linarith only [hw.1]
  have lt : r<1 := by dsimp [r];linarith only [hw.2]
  have hw' : w∈Set.Ioo 0 r := ⟨hw.1,by dsimp [r];linarith only [hw.2]⟩
  refine hasDerivAt_tsum_of_isPreconnected (g:=fun k t=>term m t k)
    (g':=fun k t=>m (k+1)*t^k/2) (summable_geometric_of_lt_one hr.le lt)
    (isOpen_Ioo (a:=(0:ℝ)) (b:=r)) isPreconnected_Ioo ?_ ?_ hw'
      (momentSeries _ _ bm ⟨hw.1.le,hw.2.le⟩) hw'
  · intro k x _
    have d := ((((hasDerivAt_id' x).pow (k+1)).const_mul (m (k+1))).div_const
      (2*((k:ℝ)+1)))
    unfold term
    convert d using 1
    simp only [Nat.cast_succ,Nat.add_sub_cancel,mul_one]
    field_simp
    ring
  · intro k x hx
    have a := mul_nonneg (hm (k+1)).1 (pow_nonneg hx.1.le k)
    rw [Real.norm_of_nonneg (div_nonneg a (by norm_num))]
    exact (div_le_self a (by norm_num)).trans
      ((mul_le_of_le_one_left (pow_nonneg hx.1.le k) (hm (k+1)).2).trans
        (pow_le_pow_left hx.1.le hx.2.le _))

theorem magShift (m:ℕ→ℝ) (hm:∀ k,m k∈Set.Icc 0 1) (mz:m 0=1)
    (w:ℝ) (hw:w∈Set.Ico 0 1) :
    magneticSeries m w=1+2*w*(∑' k,m (k+1)*w^k/2) := by
  rw [magneticSeries,tsum_eq_zero_add (magSummable _ hm _ hw),mz,pow_zero,mul_one,
    ←tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  rw [pow_succ]
  ring

theorem fieldRange (h:ℝ) (hh:0<h) : 1/cosh h^2∈Set.Ioo 0 1 := by
  have b := sinh_pos_iff.mpr hh
  have c : 1<cosh h^2 := by nlinarith only [cosh_sq_sub_sinh_sq h,b]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr c⟩

theorem pressureDerivative (K h:ℝ) (k:0≤K) (hh:0<h) :
    HasDerivAt (pressure K) (tanh h*magneticSeries (physicalMom K) (1/cosh h^2)) h := by
  have a := hasDerivAt_cosh h
  have b := ((a.const_mul 2).log (by positivity)).const_add (3*K)
  have t : HasDerivAt (fun x=>1/cosh x^2) (-(2*cosh h*sinh h)/(cosh h^2)^2) h := by
    simpa only [one_div,Nat.cast_ofNat,Nat.reduceSub,pow_one] using
      (a.pow 2).inv (by positivity)
  have w := fieldRange h hh
  obtain ⟨u,v⟩ := tempRange _ k
  have d := magSlope _ (momentIcc _ k) (boundedTable _ u v) _ w
  have s := b.sub (d.comp h t)
  rw [tanh_eq_sinh_div_cosh,magShift _ (momentIcc _ k) (momentZero _) _ ⟨w.1.le,w.2⟩]
  convert s using 1
  field_simp
  ring

#print axioms magSlope
#print axioms magShift
#print axioms pressureDerivative

end Audit228
end
