import Even226
set_option autoImplicit false
namespace Infra226
open Real Finset

theorem antiExp (t : ℝ) (p : 0≤t) : 2*t≤exp t-exp (-t) := by
  rcases p.eq_or_lt with h|h
  · simp [←h]
  let f := fun x=>exp x-exp (-x)
  let v := fun x=>exp x+exp (-x)
  have g (x : ℝ) : HasDerivAt f (v x) x := by
    simpa only [f,v,mul_neg,mul_one,sub_neg_eq_add] using
      ((hasDerivAt_id' x).exp.sub (hasDerivAt_id' x).neg.exp)
  obtain ⟨c,_,w⟩ := derivativeBand f v 0 t h g
  have a : 2≤v c := by
    dsimp only [v]
    linarith only [add_one_le_exp c,add_one_le_exp (-c)]
  simp only [f,neg_zero,sub_self,sub_zero] at w
  linarith only [w,mul_le_mul_of_nonneg_left a h.le]

theorem expPair (t : ℝ) : 2+t^2≤exp t+exp (-t) := by
  have g (x : ℝ) (p : 0≤x) : 2+x^2≤exp x+exp (-x) := by
    have a := antiExp (x/2) (by positivity)
    have y := pow_le_pow_left (show 0≤2*(x/2) by positivity) a 2
    rw [sub_sq,pow_two,pow_two,pow_two,←exp_add,←exp_add,
      mul_assoc 2 (exp _) (exp _),←exp_add] at y
    ring_nf at y
    simp only [exp_zero] at y
    linarith only [y]
  rcases le_total 0 t with h|h
  · exact g t h
  · simpa only [neg_sq,neg_neg,add_comm (exp (-t))] using g (-t) (neg_nonneg.mpr h)

theorem subGauss (q b : ℝ) (h : 0≤b)
    (p : ∀x:ℝ, 2+x^2*q≤2*exp (b*x^2/2)) : q≤b := by
  by_contra z
  have a := lt_of_not_ge z
  have tq : 0<q := h.trans_lt a
  have d : 0<q*(b+1) := by positivity
  let x := sqrt ((q-b)/(q*(b+1)))
  have i : x^2*(q*(b+1))=q-b := by
    rw [show x^2=(q-b)/(q*(b+1)) from Real.sq_sqrt
      (div_nonneg (sub_nonneg.mpr a.le) d.le),div_mul_cancel₀ _ d.ne']
  have c : 0≤b*x^2/2 := by positivity
  have l : b*x^2/2<1 := by
    apply (mul_lt_mul_right tq).mp
    linarith only [i,h,tq,mul_nonneg (sq_nonneg x) tq.le]
  have e := (p x).trans (mul_le_mul_of_nonneg_left (exp_bound_div_one_sub_of_interval c l)
    (by norm_num : (0:ℝ)≤2))
  rw [←mul_div_assoc,le_div_iff (sub_pos.mpr l)] at e
  have u : 0<x^2 := by
    dsimp only [x]
    have : 0<q-b := sub_pos.mpr a
    positivity
  linarith only [e,congrArg (fun y=>x^2*y) i,mul_pos u (sub_pos.mpr a),mul_nonneg (sq_nonneg (x^2)) tq.le]

theorem mgf {I : Type*} (S : Finset I) (w g : I→ℝ) (a : ℝ)
    (v : 0≤a) (r : ∀i∈S,0≤w i) (u : 0<∑i∈S,w i)
    (h : ∀x, (∑i∈S,w i*exp (x*g i))≤(∑i∈S,w i)*exp (a*x^2/2)) :
    ∑i∈S,w i*(g i)^2≤(∑i∈S,w i)*a := by
  rw [mul_comm _ a,←div_le_iff u]
  apply subGauss _ _ v
  intro x
  have c : (∑i∈S,(w i*2+x^2*(w i*(g i)^2)))≤
      ∑i∈S,(w i*exp (x*g i)+w i*exp (-x*g i)) := by
    apply sum_le_sum
    intro i j
    have t := mul_le_mul_of_nonneg_left (expPair (x*g i)) (r i j)
    rw [neg_mul]
    linarith only [t]
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←mul_sum] at c
  rw [←mul_div_assoc,←le_sub_iff_add_le',div_le_iff u]
  have t := h (-x)
  rw [neg_sq] at t
  linarith only [c,h x,t]

#print axioms expPair
#print axioms subGauss
#print axioms mgf
end Infra226
