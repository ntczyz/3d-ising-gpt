import BranchTrain144
import Mathlib.Tactic.Positivity

namespace BranchApprox144

/-- The pair is T_n(x), U_(n-1)(x), with U_(-1)=0. -/
def cs {R : Type*} [CommRing R] (x : R) : ℕ → R × R
  | 0 => (1,0)
  | n+1 => let (a,b) := cs x n
           (x*a-(1-x^2)*b,a+x*b)

theorem rotation {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (cs x n).1^2+(1-x^2)*(cs x n).2^2=1 := by
  induction n with
  | zero => simp [cs]
  | succ n ih =>
    simp only [cs]
    linear_combination ih

theorem interval_control (x : ℝ) (hx : x^2≤1) (n : ℕ) : (cs x n).1^2≤1 := by
  have h := rotation x n
  linarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (cs x n).2)]

/-- The resolvent sandwich holds pointwise and thus under any positive
spectral measure. The approximant has polynomial degree at most 2n-1. -/
theorem resolvent_sandwich (x a b : ℝ) (hx : x<1) (ha : a^2≤1) (hb : b≠0) :
    0 ≤ 1/(1-x)-(1-(a/b)^2)/(1-x) ∧
      1/(1-x)-(1-(a/b)^2)/(1-x) ≤ (1/(1-x))/b^2 := by
  have eq : 1/(1-x)-(1-(a/b)^2)/(1-x) = a^2/b^2/(1-x) := by
    field_simp [ne_of_gt (sub_pos.mpr hx),hb]
  rw [eq]
  constructor
  · exact div_nonneg (div_nonneg (sq_nonneg a) (sq_nonneg b)) (sub_nonneg.mpr hx.le)
  · rw [div_right_comm (1:ℝ) (1-x) (b^2)]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ha (sq_nonneg b))
      (sub_nonneg.mpr hx.le)

def tilt (t p : ℚ) : ℚ :=
  let d := 1-5/2*t+t^2
  (1-t^2)/(d+p*t^2-p*t^2/(d+t^2))

/-- Integer trial vector for each incoming step type. Up/down weights are
2t and t/2, corresponding to the two-sided height-generating parameter 2. -/
theorem nonbacktracking_trial :
    let t : ℚ := 11/50
    t*(2*384+2*262)<3/4*384 ∧ t*(242/2+2*262)<3/4*242 ∧
    t*(2*317+353)<3/4*317 ∧ t*(200/2+353)<3/4*200 ∧
    t*(2*317+200/2)<3/4*262 ∧ t*(2*384+242/2+262)<3/4*353 := by norm_num

theorem approximation_bounds :
    let t : ℚ := 11/50
    let q := t^2*((BranchTrain144.susc t 0)^2+
        2*(BranchTrain144.susc t 1)^2+(BranchTrain144.susc t 2)^2)
    let q₂ := t^2*((tilt t 0)^2+2*(tilt t 1)^2+(tilt t 2)^2)
    let c := tilt t 0+2*tilt t 1+tilt t 2
    let b := (cs (1/q) 10).1
    0<b ∧ 50*t^2*(14561686601478/10^20)/((1-q)*b^2)<232/10^19 ∧
    0<q₂ ∧ q₂<845/1000 ∧ c<834/100 ∧
    t^2*c^2*(50*(1+518/1000)/(1-q₂)^2+32+12*(2*q₂+518/1000))/
       (3*4^48)<453/10^28 := by
  norm_num [BranchTrain144.susc,tilt,cs]

#print axioms rotation
#print axioms interval_control
#print axioms resolvent_sandwich
#print axioms nonbacktracking_trial
#print axioms approximation_bounds
end BranchApprox144
