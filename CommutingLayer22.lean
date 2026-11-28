import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CommutingLayer22
noncomputable section

structure V where
  p : ℝ
  q : ℝ
  r : ℝ
  s : ℝ
def dot (u v : V) := u.p*v.p+u.q*v.q+u.r*v.r+u.s*v.s
def single (a x : ℝ) : V :=
  ⟨a*(x^3+x), a^2*(x^4+6*x^2+1), 2*a^2*(x^3+x), a^3*(x^3+x)⟩
def adjacent (a x : ℝ) : V :=
  ⟨4*a*x^2,2*a^2*(x^3+x),a^2*(x^4+2*x^2+1),4*a^3*x^2⟩
def fullRow (a x : ℝ) : V :=
  ⟨x^4+1,4*a*(x^3+x),4*a*x^2,2*a^2*x^2⟩
def checker (a x : ℝ) : V :=
  ⟨2*a^2*x^2,a^3*(x^3+x),2*a^3*x^2,a^4*(x^4+1)⟩
def mixed (a x b y : ℝ) := dot (single a x) (adjacent b y) -
  dot (single b y) (adjacent a x)
def extreme (a x b y : ℝ) := dot (fullRow a x) (checker b y) -
  dot (fullRow b y) (checker a x)
def common (a b x : ℝ) := (x^4+1)*2*x^2 + 4*(a*b)*(x^3+x)^2 +
  8*(a*b)*x^4 + 2*(a*b)^2*x^2*(x^4+1)
theorem factor_mixed (a x b y : ℝ) :
    mixed a x b y = 4*a*b*x*y*(x-y)*(a*b-1)^2*(x*y-1) := by
  unfold mixed dot single adjacent
  ring
theorem factor_extreme (a b x : ℝ) :
    extreme a x b x = (b^2-a^2)*common a b x := by
  unfold extreme dot fullRow checker common
  ring

theorem rigidity {a x b y : ℝ} (ha : 0<a) (hb : 0<b) (hx : 0<x) (hy : 0<y)
    (ha' : a<1) (hb' : b<1) (hx' : x<1) (hy' : y<1)
    (h : mixed a x b y=0) (j : extreme a x b y=0) : x=y ∧ a=b := by
  have hab : a*b<1 := by nlinarith [mul_pos ha (sub_pos.mpr hb')]
  have hxy : x*y<1 := by nlinarith [mul_pos hx (sub_pos.mpr hy')]
  rw [factor_mixed] at h
  have hr : 0 < 4*a*b*x*y*(a*b-1)^2*(1-x*y) := by
    have hsq := sq_pos_of_ne_zero (ne_of_lt (sub_neg.mpr hab))
    have hlast := sub_pos.mpr hxy
    positivity
  have same : x=y := by
    by_contra hn
    have bad := mul_ne_zero (ne_of_gt hr) (sub_ne_zero.mpr hn)
    apply bad
    linarith only [h]
  subst y
  rw [factor_extreme] at j
  have hc : 0 < common a b x := by unfold common; positivity
  have hsq := (mul_eq_zero.mp j).resolve_right (ne_of_gt hc)
  have square : a*a=b*b := by linarith only [hsq]
  have eqab : a=b := (mul_self_inj_of_nonneg ha.le hb.le).mp square
  exact ⟨rfl,eqab⟩

end
end CommutingLayer22
