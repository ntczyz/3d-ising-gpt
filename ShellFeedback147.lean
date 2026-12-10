import Transfer147
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

namespace ShellFeedback147
open scoped BigOperators
open Transfer147

/-- Actual shell-to-shell entries before the physical factor 1/2. -/
theorem grid_counts :
    (∑ r ∈ dirs, ∑ s ∈ dirs, (4 : ℤ) * ((walks r s).card : ℤ)) = 80 ∧
    (∑ r ∈ dirs, ∑ s ∈ dirs, physical r s) = 20 := by decide

theorem fixed_span (n : ℝ) :
    10*(n+1) + 40*n*(n+1)/2 = 10*(n+1)*(2*n+1) := by ring

/-- With the symmetric source at both ends, each entry of the intermediate
four-component vector has the same value x. The two physical 1/2 factors are
already present on the right after projecting onto the source. -/
theorem shell_insertion (x : ℝ) :
    ((4*x^2+4*x^2)-(4*x)^2)/2 = -(2*x)^2 := by ring

/-- The source has squared norm two. R is its normalized resolvent entry,
Q its entry of the squared resolvent, and Q=-R'. -/
theorem shell_first (l R Q : ℝ) :
    (l*R-2)-2 + (3/4)*(l^2*Q-2*l*R+2)-8*Q-l*(l*Q-R)-R^2 =
    -(l^2/4+8)*Q + l*R/2-R^2-5/2 := by ring

theorem characteristic (t l : ℝ) :
    let k := 3*l^2/4-8
    let D := 1+t*l+t^2*k
    (l+t*k)-l*D = -t*(l^2/4+8)-t^2*l*k := by
  dsimp; ring

theorem keep_spectral_root (t l : ℝ) :
    let k := 3*l^2/4-8
    (1+t*l+t^2*k)-t*(l+t*k)=1 := by dsimp; ring

theorem riccati_shift (l R R' : ℝ) :
    (l^2/4+8)*R'+l*R/2-R^2-5/2-(l^2/4+8)*R' =
      l*R/2-R^2-5/2 := by ring

/-- Exact divisibility by t² after the characteristic shift and the scalar
normalization. This entails the first-order Mobius resummation. -/
theorem mobius_remainder (t l R : ℝ) :
    let c := l*R/2-R^2-5/2
    (1+t*R)*((1-t*l/2)*(R+t*c)+5*t/2)-R =
       t^2*(-R^3-(1+t*R)*l*c/2) := by dsimp; ring

theorem split_quadratic (a p q z c x : ℝ)
    (hs : a*(p+q) = -z) (hp : -a*p*q=c) :
    c-z*x-a*x^2 = a*(p-x)*(x-q) := by
  linear_combination -hp - x*hs

theorem two_poles (a p q x : ℝ) (ha : a ≠ 0) (h : p ≠ q)
    (hp : p ≠ x) (hq : q ≠ x) :
    (1/(p-x)-1/(q-x))/(a*(p-q)) = 1/(a*(p-x)*(x-q)) := by
  field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr hp,sub_ne_zero.mpr hq,
    sub_ne_zero.mpr (Ne.symm hq)]
  ring

theorem rank_one (u v c : ℝ) (hn : 1+c*u ≠ 0) (eqn : v=u-c*u*v) :
    v=u/(1+c*u) := by
  apply (eq_div_iff hn).mpr
  linear_combination eqn

theorem derivative_free (l h G W : ℝ)
    (hdef : h=(l-1/G)/8) :
    (1+W/G)/8 = (1+W*(l-8*h))/8 := by rw [hdef]; ring

/-- Reciprocal logarithmic derivative W=G'/G of the square-lattice kernel.
The premise is the zero-balanced Gauss equation written in lambda. -/
theorem elliptic_riccati (l G G' G'' W W' : ℝ) (hn : G ≠ 0)
    (ode : l*(l^2-64)*G''+(3*l^2-64)*G'+l*G=0)
    (one : G'=W*G) (two : G''=(W'+W^2)*G) :
    l*(l^2-64)*(W'+W^2)+(3*l^2-64)*W+l=0 := by
  apply (mul_eq_zero.mp (show (l*(l^2-64)*(W'+W^2)+(3*l^2-64)*W+l)*G=0 by
    rw [one,two] at ode
    linear_combination ode)).resolve_right hn

#print axioms grid_counts
#print axioms shell_first
#print axioms characteristic
#print axioms mobius_remainder
#print axioms split_quadratic
#print axioms two_poles
#print axioms rank_one
#print axioms elliptic_riccati
end ShellFeedback147
