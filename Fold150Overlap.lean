import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators
namespace Fold150Overlap
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def weight (q : ℝ) (s t : Bool) := if s=t then q else q⁻¹

theorem color_edge (q : ℝ) (hq : q ≠ 0) (a b x y : Bool) :
    weight q x y * weight q (xor x a) (xor y b) =
      if a=b then weight (q^2) x y else 1 := by
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp [weight, hq, sq, mul_inv_cancel, inv_mul_cancel]

def W (E : Finset (I × I)) (q : I × I → ℝ) (x : I → Bool) :=
    ∏ e ∈ E, weight (q e) (x e.1) (x e.2)
def flip (x a : I → Bool) := fun i => xor (x i) (a i)

theorem color_product (E : Finset (I × I)) (q : I × I → ℝ)
    (hq : ∀ e, q e ≠ 0) (x a : I → Bool) :
    W E q x * W E q (flip x a) =
      ∏ e ∈ E, if a e.1=a e.2 then weight ((q e)^2) (x e.1) (x e.2) else 1 := by
  rw [W,W,← prod_mul_distrib]
  exact prod_congr rfl (fun e _ => color_edge _ (hq e) _ _ _ _)

theorem color_bijection (f : (I → Bool) → (I → Bool) → ℝ) :
    (∑ x, ∑ y, f x y) = ∑ x, ∑ a, f x (flip x a) := by
  apply sum_congr rfl
  intro x _
  have h : Function.Involutive (flip x) := by
    intro a
    funext i
    simp only [flip]
    cases x i <;> cases a i <;> rfl
  exact (Fintype.sum_equiv (Equiv.ofBijective (flip x) h.bijective) _ _ (fun _ => rfl)).symm

def mix (p x y : ℝ) := (1-p)*x+p*y

theorem color_covariance (p x y u v : ℝ) :
    mix p x y * mix p u v - mix p (x*u) (y*v) =
      p*(1-p)*(y-x)*(u-v) := by
  unfold mix
  ring

theorem competition (p x y u v a d e : ℝ)
    (hp : a ≤ p) (hp' : a ≤ 1-p) (ha : 0 ≤ a)
    (hd : d ≤ y-x) (hd' : 0 ≤ d) (he : e ≤ u-v) (he' : 0 ≤ e) :
    a^2*d*e ≤ mix p x y * mix p u v - mix p (x*u) (y*v) := by
  rw [color_covariance,sq]
  exact mul_le_mul (mul_le_mul (mul_le_mul hp hp' ha (ha.trans hp)) hd hd'
    (mul_nonneg (ha.trans hp) (ha.trans hp'))) he he'
      (mul_nonneg (mul_nonneg (ha.trans hp) (ha.trans hp')) (hd'.trans hd))

-- F and G are the conditional correlations with the central color
-- averaged out. Covariance between their conditional means has the
-- required sign by the association of the remaining colors.
theorem average_gap (w F G H d : I → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hfg : (∑ i, w i * (F i*G i)) ≤ (∑ i,w i*F i)*(∑ i,w i*G i))
    (hd : ∀ i, d i ≤ F i*G i-H i) :
    (∑ i,w i*d i) ≤ (∑ i,w i*F i)*(∑ i,w i*G i) - ∑ i,w i*H i := by
  refine le_trans ?_ (sub_le_sub_right hfg _)
  rw [← sum_sub_distrib]
  exact sum_le_sum (fun i _ => by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hd i) (hw i))

theorem bridge (x y z s : ℝ) (h : 1+s*y ≠ 0) :
    (x+s*z)/(1+s*y)-x = s*(z-x*y)/(1+s*y) := by
  field_simp
  ring

theorem competition_update (x y z t δ : ℝ)
    (h : δ ≤ x*y-z) (ht : 0<t) (hx : 0≤x) (hu : x≤1) (hd : 0<δ) :
    0 < t*δ/(1+t) ∧ t*δ/(1+t) ≤ y - (y+t*z)/(1+t*x) := by
  refine ⟨by positivity,?_⟩
  rw [← neg_sub,bridge y x z t (by positivity),← neg_div,← mul_neg,neg_sub,mul_comm y]
  rw [div_le_div_iff (by positivity) (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h ht.le) (by nlinarith)
    (by positivity) (mul_nonneg ht.le (hd.le.trans h))

-- The four-spin marginal has probabilities
-- (1 ± x ± y ± z)/4 on the two pair products.
def oddsDen (x y z : ℝ) := (1-z)^2-(x-y)^2
def oddsNum (x y z : ℝ) := (1+z)^2-(x+y)^2

theorem odds_difference (x y z : ℝ) :
    oddsDen x y z - oddsNum x y z = 4*(x*y-z) := by
  unfold oddsDen oddsNum
  ring

theorem negative_four_body (x y z δ : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hn : 0 < oddsNum x y z) (hd : 0 < oddsDen x y z)
    (hp : 0 < δ) (h : δ ≤ x*y-z) :
    Real.log (oddsNum x y z / oddsDen x y z)/4 ≤ -δ := by
  have hu : oddsDen x y z ≤ 1 := by
    unfold oddsDen
    nlinarith [sq_nonneg (x-y)]
  have hr : oddsNum x y z / oddsDen x y z ≤ 1-4*δ := by
    rw [div_le_iff hd]
    nlinarith [odds_difference x y z,mul_le_mul_of_nonneg_left hu hp.le]
  linarith [Real.log_le_sub_one_of_pos (div_pos hn hd)]

-- A bounded local correction to the conditional mean cannot generate
-- more than its size in covariance with a sign.
theorem range_obstruction (p u v c ε : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ ε)
    (hu : |u-c| ≤ 2*ε) (hv : |v-c| ≤ 2*ε) :
    mix p u v * mix p (-1) 1 - mix p (-u) v ≤ 2*ε := by
  have hm : u-v ≤ 4*ε := by
    have h := (abs_le.mp hu).2
    have g := (abs_le.mp hv).1
    linarith
  have h' : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (2*p-1)]
  have bb := mul_le_mul_of_nonneg_left hm (mul_nonneg hp (sub_nonneg.mpr hp'))
  have cc := mul_le_mul_of_nonneg_right h' he
  unfold mix
  nlinarith

#print axioms color_product
#print axioms color_bijection
#print axioms competition
#print axioms average_gap
#print axioms competition_update
#print axioms negative_four_body
#print axioms range_obstruction
end
end Fold150Overlap
