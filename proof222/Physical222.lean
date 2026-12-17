import Single222
import Output222
set_option autoImplicit false
namespace Rays222
open Real Interval221
variable {v r : ℝ}

theorem trueT (K : ℝ) :
    (1-exp (-(2*K)))/(1+exp (-(2*K)))=(exp K-exp (-K))/(exp K+exp (-K)) := by
  rw [show -(2*K)=-K+ -K by ring,exp_add,exp_neg,
    div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring_nf; simp

theorem trueRatio (a b v y : ℝ) (h : 0<a) (p : 0<b) (j : 0<v) (k : 0<y) :
    (a*y+v*b)/(v*a*y+b) = step v (y*(a/b)) := by
  unfold step
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

theorem edgeOdd (v x : ℝ) (h : 0<v) (u : 0<x) :
    (step v x-1)/(step v x+1)=(1-v)/(1+v)*((x-1)/(x+1)) := by
  have i := stepPos h u
  rw [div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity)]
  unfold step
  field_simp
  ring

theorem bandCover (a : 0<v) (b : v≤3/4) (q : v<r) (h : step v (v^4*r)=r) :
    2*log r < log v := by
  have g := a.trans q
  have k := window _ _ a b g h
  have f : 0<(1-v)^2 := sq_pos_of_pos (by linarith)
  have d : r*r<v := by
    apply (mul_lt_mul_right (show 0<1+v^2 by positivity)).mp
    linarith only [mul_pos a f,k]
  rw [two_mul,←log_mul g.ne' g.ne']
  exact log_lt_log (by positivity) d

theorem physical (a : 0<v) (b : v≤3/4) :
    ∃r:ℝ,v<r ∧ r<1 ∧ step v (v^4*r)=r ∧ ∀ n:ℕ,∀ z:ℝ,
    2*log (step v r)≤z → z≤-2*log (step v r) →
    ∃ x y, law v n x ∧ law v n y ∧
    |log (step v x * step v y) - z|≤2*((1-v)/(1+v))^n*(r⁻¹/r-1) := by
  obtain ⟨r,q,h,t,M⟩ := twoRays a b (stepGood a (by linarith) star)
  refine ⟨r,q,h,t,?_⟩
  intro n z lo hi
  have j : z≤2*log (step v r⁻¹) := by
    rw [flipEdge a (a.trans q),log_inv]
    linarith
  obtain ⟨x,y,X,Y,w⟩ := M n z lo j
  refine ⟨x,y,X,Y,?_⟩
  have p := a.trans q
  have i := stepPos a (p.trans (enclosure a q h t X).1)
  have m := stepPos a (p.trans (enclosure a q h t Y).1)
  rw [log_mul i.ne' m.ne']
  exact w

theorem exchangeGap (q u w : ℝ) (p : 0<q) (r : q<1) (j : u<1) (s : w<1) :
    (exchange q u-exchange q w)*divisor q u*divisor q w=2*q*(1-q)^2*(w-u) := by
  unfold exchange
  field_simp [(denomPos _ _ p r j).ne',(denomPos _ _ p r s).ne']
  unfold divisor
  ring

#print axioms trueT
#print axioms trueRatio
#print axioms edgeOdd
#print axioms bandCover
#print axioms physical
#print axioms exchangeGap
end Rays222
