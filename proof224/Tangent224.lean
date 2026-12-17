import Quad223
set_option autoImplicit false
namespace Release224
open Finset Real
noncomputable section
variable {I : Type}
def total (E : Finset I) (a : I→ℝ) := ∑i∈E,exp (a i)
def av (E : Finset I) (a f : I→ℝ) := ∑i∈E,exp (a i)/total E a*f i

theorem tangent (E : Finset I) (a b : I→ℝ) (h : E.Nonempty) :
    av E a (fun i=>b i-a i)≤log (total E b)-log (total E a) := by
  let x := total E a
  let y := total E b
  have p : 0<x := sum_pos (fun _ _=>exp_pos _) h
  have q : 0<y := sum_pos (fun _ _=>exp_pos _) h
  have m : ∑i∈E,exp (a i)/x=1 := by rw [←sum_div];exact div_self p.ne'
  have n : ∑i∈E,exp (b i)/y=1 := by rw [←sum_div];exact div_self q.ne'
  have g : ∀i:I,exp (a i)/x*(b i-a i) ≤
      exp (b i)/y-exp (a i)/x+exp (a i)/x*(log y-log x) := by
    intro i
    have l := div_pos (exp_pos (a i)) p
    have f := div_pos (exp_pos (b i)) q
    have r := log_le_sub_one_of_pos (div_pos f l)
    rw [log_div f.ne' l.ne',log_div (exp_ne_zero _) q.ne',log_div (exp_ne_zero _) p.ne',
      log_exp,log_exp] at r
    have z := mul_le_mul_of_nonneg_right r l.le
    rw [sub_mul _ (1:ℝ),div_mul_cancel₀ _ l.ne'] at z
    linarith only [z]
  have r := sum_le_sum (s:=E) fun i _=>g i
  rw [sum_add_distrib,sum_sub_distrib,←sum_mul,n,m] at r
  simpa only [sub_self,zero_add,one_mul] using r

theorem boundPressure (E : Finset I) (a b : I→ℝ) (h : E.Nonempty) (r : ℝ)
    (p : ∀ i∈E, b i≤a i+r) : log (total E b)-log (total E a) ≤ r := by
  have u : 0<total E b := sum_pos (fun _ _=>exp_pos _) h
  have v : 0<total E a := sum_pos (fun _ _=>exp_pos _) h
  have m : total E b≤total E a*exp r := by
    rw [total,total,sum_mul]
    exact sum_le_sum fun i z=>by rw [←exp_add];exact exp_le_exp.mpr (p i z)
  have g := log_le_log u m
  rw [log_mul v.ne' (exp_ne_zero _),log_exp] at g
  linarith

theorem tilt (E : Finset I) (a J : I→ℝ) (h : E.Nonempty) (x y : ℝ) :
    (y-x)*av E (fun i=>a i+x*J i) J≤log (total E (fun i=>a i+y*J i))-
      log (total E (fun i=>a i+x*J i)) := by
  refine le_trans (le_of_eq ?_) (tangent E _ _ h)
  rw [av,av,mul_sum]
  exact sum_congr rfl fun _ _=>by ring

theorem tiltPair (E : Finset I) (a J : I→ℝ) (h : E.Nonempty) (x y : ℝ) :
    log (total E (fun i=>a i+y*J i))-log (total E (fun i=>a i+x*J i))≤
      (y-x)*av E (fun i=>a i+y*J i) J := by
  linarith only [tilt E a J h y x]

#print axioms tangent
#print axioms boundPressure
#print axioms tilt
#print axioms tiltPair
end
end Release224
