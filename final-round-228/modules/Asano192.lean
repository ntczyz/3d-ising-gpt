import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Multivariate Lee--Yang via a two-variable contraction. Use normSq
so all arguments, including the limit at the unit circle, are algebraic. -/
namespace Asano192
open Complex
noncomputable section
def inside (z : ℂ) := normSq z<1
def safe (a b c d : ℂ) :=
  ∀ x y : ℂ, inside x → inside y → a+b*x+c*y+d*x*y≠0

theorem affine (a b : ℂ) (h : ∀ x, inside x → a+b*x≠0) :
    normSq b ≤ normSq a := by
  by_contra! z
  have p := lt_of_le_of_lt (normSq_nonneg _) z
  have bn := normSq_pos.mp p
  have e : inside (-a/b) := by
    rw [inside,normSq_div,normSq_neg,div_lt_iff p,one_mul]
    exact z
  apply h _ e
  field_simp
  ring

theorem small (a b x : ℂ) (pa : a≠0) (le : normSq b ≤ normSq a)
    (hx : inside x) : a+b*x≠0 := by
  intro e
  have m := mul_lt_mul_of_pos_left hx (normSq_pos.mpr pa)
  have u := mul_le_mul_of_nonneg_right le (normSq_nonneg x)
  have g : a= -(b*x) := eq_neg_of_add_eq_zero_left e
  have k := congrArg normSq g
  rw [normSq_neg,normSq_mul] at k
  linarith only [m,u,k]

theorem both (a b : ℂ) (r : ℝ) :
    normSq (a+b*r)+normSq (a-b*r)=2*normSq a+2*(r*r)*normSq b := by
  rw [normSq_add,normSq_sub,normSq_mul,normSq_ofReal]
  ring

theorem slice (a b c d : ℂ) (h : safe a b c d)
    (r : ℝ) (u : r*r<1) :
    normSq c+r*r*normSq d ≤ normSq a+r*r*normSq b := by
  have k (x : ℂ) (hx : inside x) : normSq (c+d*x) ≤ normSq (a+b*x) := by
    apply affine
    intro y hy
    rw [add_mul,←add_assoc]
    exact h x y hx hy
  have g := k r (by rwa [inside,normSq_ofReal])
  have f := k (-r) (by rwa [inside,normSq_neg,normSq_ofReal])
  rw [mul_neg,mul_neg,←sub_eq_add_neg,←sub_eq_add_neg] at f
  linarith only [g,f,both a b r,both c d r]

theorem radial (a d : ℝ) (ha : 0≤a)
    (h : ∀ r : ℝ, r*r<1 → r*r*d ≤ a) : d≤a := by
  by_contra! k
  have p : 0<d := ha.trans_lt k
  let r := (a+d)/(2*d)
  have u : r<1 := by dsimp [r]; rw [div_lt_iff (by positivity : 0<2*d)]; linarith
  have v : 0≤r := by dsimp [r]; positivity
  have w := h r (by nlinarith)
  have g : r*(2*d)=a+d := div_mul_cancel₀ _ (by positivity)
  have f : 0<(d-a)^2 := pow_pos (by linarith) _
  have m := mul_le_mul_of_nonneg_right w p.le
  have n := congrArg (fun y : ℝ => y^2) g
  dsimp only at n
  linarith only [f,m,n]

theorem contract (a b c d : ℂ) (h : safe a b c d) (z : ℂ) (hz : inside z) :
    a+d*z≠0 := by
  have u : safe a c b d := by
    intro x y hx hy e
    apply h y x hy hx
    linear_combination e
  have e : normSq d≤normSq a := by
    apply radial _ _ (normSq_nonneg _)
    intro r hr
    have k := mul_nonneg (sub_nonneg.mpr hr.le)
      (add_nonneg (normSq_nonneg b) (normSq_nonneg c))
    linarith only [k,slice a b c d h r hr,slice a c b d u r hr]
  have zero : inside 0 := by norm_num [inside]
  have t := h 0 0 zero zero
  exact small _ _ _ (by simpa using t) e hz

theorem edge (q : ℝ) (h : 0≤q) (g : q≤1) : safe 1 q q 1 := by
  intro x y hx hy
  have p : (1:ℂ)+(q:ℂ)*x≠0 := by
    apply small _ _ _ one_ne_zero _ hx
    rw [normSq_ofReal,normSq_one]
    nlinarith
  have k : normSq ((q:ℂ)+x) ≤ normSq (1+(q:ℂ)*x) := by
    have m := mul_nonneg (show 0≤1-q*q by nlinarith) (sub_nonneg.mpr (le_of_lt hx))
    simp only [normSq_apply,add_re,add_im,one_re,one_im,ofReal_re,ofReal_im,mul_re,mul_im] at *
    linarith only [m]
  rw [one_mul,add_assoc _ ((q:ℂ)*y),←add_mul]
  exact small _ _ _ p k hy

#print axioms affine
#print axioms small
#print axioms slice
#print axioms radial
#print axioms contract
#print axioms edge
end
end Asano192
