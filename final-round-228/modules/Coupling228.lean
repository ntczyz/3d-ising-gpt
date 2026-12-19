import Fugacity228
import Slope228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem tempRange (K:ℝ) (k:0≤K) : exp (-2*K)∈Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith only [k])⟩

theorem fugInv (t:ℝ) (h:t∈Set.Icc 0 1) : fug (fug t)=t := by
  have p : 0<1+t := by linarith only [h.1]
  have b : 0<1+fug t := by linarith only [(fugRange t h).1]
  rw [fug,div_eq_iff b.ne',fug]
  field_simp
  ring

theorem realChange (h:ℝ) :
    let u := fug (exp (-2* |h|))
    1-u^2=1/cosh h^2 ∧ |h| +(log 2-log (1+u))=log (2*cosh h) := by
  let t := exp (-2* |h|)
  have b : 0<1+t := by positivity
  have a : exp |h| *(1+t)=2*cosh h := by
    dsimp only [t]
    rw [mul_add,mul_one,←exp_add,←cosh_abs h,cosh_eq]
    rw [show |h| + -2* |h| = - |h| by ring]
    ring
  have j : exp |h| ^2*t=1 := by
    dsimp only [t]
    rw [sq,←exp_add,←exp_add,show |h| + |h| + -2* |h| =0 by ring,exp_zero]
  have c : cosh h=exp |h| *(1+t)/2 := by linarith only [a]
  have d : 1+fug t=2/(1+t) := by
    rw [fug]
    field_simp
    ring
  change 1-fug t^2=1/cosh h^2 ∧ |h| +(log 2-log (1+fug t))=log (2*cosh h)
  constructor
  · rw [fug,c,eq_div_iff (by positivity)]
    calc
      _ = exp |h| ^2*t := by field_simp;ring
      _ = _ := j
  · rw [d,←a,log_div (by norm_num) b.ne',log_mul (exp_pos _).ne' b.ne',log_exp]
    ring

theorem waveRange (h:ℝ) : 1/cosh h^2∈Set.Icc (0:ℝ) 1 := by
  rw [←(realChange h).1]
  exact wave _ (fugRange _ (tempRange _ (abs_nonneg h)))

#print axioms realChange
#print axioms waveRange
#print axioms fugInv

end Audit228
end
