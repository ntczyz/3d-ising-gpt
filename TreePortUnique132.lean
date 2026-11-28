import TreeEnergy132

namespace TreePortUnique132
open TreeRealRatio132

/-- Only a lower bound on a candidate root is needed in the small-w region. -/
theorem bounded_root (w d : ℝ) (hw : 0≤w) (small : w<1) (separation : 2*w^4<1)
    (lower : -1≤d) (eqn : w^4*d^2+(1-w^4)*d-w^2=0) : d=portLimit w := by
  by_cases zero : w=0
  · subst w
    simpa [portLimit,plus,discr] using eqn
  have own := TreeEnergy132.equation w (lt_of_le_of_ne hw (Ne.symm zero)) small
  have non := limit_nonneg w hw small.le
  have pos : 0<1-w^4+w^4*(d+portLimit w) := by
    nlinarith only [separation,mul_nonneg (pow_nonneg hw 4) (show 0≤d+portLimit w+1 by linarith only [lower,non])]
  have split : (d-portLimit w)*(1-w^4+w^4*(d+portLimit w))=0 := by
    linear_combination eqn-own
  exact sub_eq_zero.mp ((mul_eq_zero.mp split).resolve_right pos.ne')

theorem disk (w d : ℝ) (hw : 0≤w) (small : w≤1/140) (lower : -1≤d)
    (eqn : w^4*d^2+(1-w^4)*d-w^2=0) : d=portLimit w := by
  have cap := pow_le_pow_left hw small 4
  apply bounded_root w d hw (by linarith) _ lower eqn
  norm_num at cap
  linarith only [cap]

#print axioms disk
end TreePortUnique132
