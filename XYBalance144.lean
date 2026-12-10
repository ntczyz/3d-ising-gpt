import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace XYBalance144

noncomputable section

/-- In the conjugated real X basis a row flipping one site contains only this
affine function of the local field. b denotes exp(2 K). -/
def balance (a l b : ℝ) (d : ℕ) : Prop :=
  a-l*d = b^d*(a+l*d)

theorem degree_three (a l b : ℝ) (hb : 1<b)
    (h₁ : balance a l b 1) (h₃ : balance a l b 3) : a=0 ∧ l=0 := by
  simp [balance] at h₁ h₃
  have elim : (b-1)^3*(b+1)*l=0 := by
    linear_combination (1-b)/2*h₃-(1-b^3)/2*h₁
  have nz : (b-1)^3*(b+1) ≠ 0 := by
    have : 0 < b-1 := by linarith
    positivity
  have hl := (mul_eq_zero.mp elim).resolve_left nz
  subst l
  simp at h₁
  constructor
  · by_contra ha
    have hi : (1-b)*a=0 := by linarith
    exact ha ((mul_eq_zero.mp hi).resolve_left (by linarith))
  · rfl

theorem degree_four (a l b : ℝ) (hb : 1<b)
    (h₂ : balance a l b 2) (h₄ : balance a l b 4) : a=0 ∧ l=0 := by
  simp [balance] at h₂ h₄
  have elim : (b^2-1)^3*l=0 := by
    linear_combination (1-b^2)/2*h₄-(1-b^4)/2*h₂
  have hb₂ : 1<b^2 := by nlinarith [sq_nonneg (b-1)]
  have nz : (b^2-1)^3 ≠ 0 := by
    have : 0 < b^2-1 := by linarith
    positivity
  have hl := (mul_eq_zero.mp elim).resolve_left nz
  subst l
  simp at h₂
  constructor
  · have hi : (1-b^2)*a=0 := by linarith
    exact (mul_eq_zero.mp hi).resolve_left (by linarith)
  · rfl

/-- The local odd Fourier polynomial has a strictly nonzero triple character.
w=tanh(2K); tanh(4K)=2w/(1+w^2). -/
theorem triple_weight (w : ℝ) (hw : 0<w) :
    (2*w/(1+w^2))/8-w/4 = -w^3/(4*(1+w^2)) ∧
    -w^3/(4*(1+w^2))<0 := by
  constructor
  · field_simp; ring
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hw _)) (by positivity)

/-- Once both single and double flip coefficients vanish, so do the original bonds. -/
theorem bond_elimination (x y c s : ℝ) (hc : c^2-s^2=1) (hs : c*s ≠ 0)
    (one : (y-x)*(c*s)=0) (two : y*c^2-x*s^2=0) : x=0 ∧ y=0 := by
  have eq := (mul_eq_zero.mp one).resolve_right hs
  have h : y=x := by linarith
  subst y
  have hx : x=0 := by linear_combination two-x*hc
  exact ⟨hx,hx⟩

/-- Four boundary environments with two independently varied neighbours.
x is the exponential of twice the field supplied by all remaining neighbours. -/
def mDiff (x a b : ℝ) :=
  (x*a*b-1)/(x*a*b+1) - (x*a-b)/(x*a+b) -
  (x*b-a)/(x*b+a) + (x-a*b)/(x+a*b)

theorem mixed_difference (x a b : ℝ) (hx : 1<x) (ha : 1<a) (hb : 1<b) :
    mDiff x a b<0 := by
  have h₁ : 0<x*a*b+1 := by positivity
  have h₂ : 0<x*a+b := by positivity
  have h₃ : 0<x*b+a := by positivity
  have h₄ : 0<x+a*b := by positivity
  have eq : mDiff x a b * ((x*a*b+1)*(x*a+b)*(x*b+a)*(x+a*b)) =
      -(2*x*a*b*(x-1)*(x+1)*(a-1)*(a+1)*(b-1)*(b+1)) := by
    unfold mDiff
    field_simp [h₁.ne',h₂.ne',h₃.ne',h₄.ne']; ring
  have hprod : 0 < (x*a*b+1)*(x*a+b)*(x*b+a)*(x+a*b) := by positivity
  have neg : mDiff x a b * ((x*a*b+1)*(x*a+b)*(x*b+a)*(x+a*b))<0 := by
    rw [eq]
    have xx : 0<x-1 := by linarith
    have aa : 0<a-1 := by linarith
    have bb : 0<b-1 := by linarith
    exact neg_neg_of_pos (by positivity)
  by_contra h
  exact (not_le_of_gt neg) (mul_nonneg (le_of_not_gt h) hprod.le)

theorem flip_pairs (z n : ℝ) (hp : z-n=0) (hm : z+n=0) : z=0 ∧ n=0 := by
  constructor <;> linarith

#print axioms degree_three
#print axioms degree_four
#print axioms triple_weight
#print axioms bond_elimination
#print axioms mixed_difference
#print axioms flip_pairs
end
end XYBalance144
