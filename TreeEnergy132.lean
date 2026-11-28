import TreeDerivative132

namespace TreeEnergy132
open TreeDerivative132 TreeRealRatio132 Filter
noncomputable section

def velocity (w h : ℝ) := (4*w^2+8*w^4*h-8*w^4*h^2)/(1-w^4+2*w^4*h)

def formula (w h : ℝ) :=
    3*h^2*velocity w h/(1+h^3) -
    3*((2*h*w^2*velocity w h+4*h^2*w^2)/(1+h^2*w^2))+
    3*((w^4*velocity w h+8*h*w^4)/(1+h*w^4)) - 12*w^6/(1+w^6)

theorem equation (w : ℝ) (hw : 0<w) (small : w<1) :
    w^4*portLimit w^2+(1-w^4)*portLimit w-w^2=0 := by
  have non : plus w≠0 := by linarith only [plus_one w hw.le small.le]
  have h : plus w^2-(1+w^4)*plus w+WalkConvergence131.b w=0 := by
    rw [←(roots w).1,←(roots w).2]; ring
  unfold portLimit
  field_simp [non]
  unfold WalkConvergence131.b at h
  linear_combination plus w*(1-w^2)*h

theorem physical_velocity (w : ℝ) (hw : 0<w) (small : w<1) :
    2*w*deriv portLimit w=velocity w (portLimit w) := by
  have p := (port_jet w hw small).final.hasDerivAt
  have eqder := ((((hasDerivAt_pow 4 w).mul (p.pow 2)).add
    (((hasDerivAt_const w (1:ℝ)).sub (hasDerivAt_pow 4 w)).mul p)).sub (hasDerivAt_pow 2 w))
  have con : (fun x : ℝ => (x^4*portLimit x^2+(1-x^4)*portLimit x)-x^2) =ᶠ[nhds w] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hw,gt_mem_nhds small] with x hx hx1
    exact equation x hx hx1
  have zero := eqder.unique ((hasDerivAt_const w (0:ℝ)).congr_of_eventuallyEq con)
  have positive := limit_nonneg w hw.le small.le
  have low := pow_lt_one hw.le small (by decide : (4:Nat)≠0)
  have den : 1-w^4+2*w^4*portLimit w≠0 := by
    have p0 := mul_nonneg (show 0≤2*w^4 by positivity) positive
    linarith only [low,p0]
  rw [velocity,eq_div_iff den]
  norm_num at zero
  linear_combination 2*w*zero

theorem explicit (w : ℝ) (hw : 0<w) (small : w<1) : limitingGain w=formula w (portLimit w) := by
  have pos := limit_nonneg w hw.le small.le
  have p := (port_jet w hw small).final.hasDerivAt
  have c := hasDerivAt_const w (1:ℝ)
  have d1 := (c.add (p.pow 3)).log (by positivity)
  have d2 := (c.add ((p.pow 2).mul (hasDerivAt_pow 2 w))).log (by positivity)
  have d3 := (c.add (p.mul (hasDerivAt_pow 4 w))).log (by positivity)
  have d4 := (c.add (hasDerivAt_pow 6 w)).log (by positivity)
  have sum := ((d1.sub (d2.const_mul 3)).add (d3.const_mul 3)).sub d4
  have logs (x : ℝ) (p0 : 0≤portLimit x) :
      Real.log (limitRatio x) = Real.log (1+portLimit x^3)-3*Real.log (1+portLimit x^2*x^2)+
        3*Real.log (1+portLimit x*x^4)-Real.log (1+x^6) := by
    unfold limitRatio correction
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast; ring
  have agrees : (fun x => Real.log (limitRatio x)) =ᶠ[nhds w] _ := by
    filter_upwards [lt_mem_nhds hw,gt_mem_nhds small] with x hx hx1
    exact logs x (limit_nonneg _ hx.le hx1.le)
  rw [limitingGain,(sum.congr_of_eventuallyEq agrees).deriv,formula,←physical_velocity w hw small]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,zero_add,zero_sub,pow_one]
  ring

theorem real_resummation (w : ℝ) (hw : 0<w) (small : w<1) :
    Tendsto (fun n => finiteGain n w) atTop (nhds (formula w (portLimit w))) :=
  explicit w hw small ▸ energy_limit w hw small

#print axioms real_resummation
end
end TreeEnergy132
