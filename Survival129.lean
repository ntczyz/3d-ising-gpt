import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace Survival129
-- q=e^(-2 times the strength of the test bond); a,b are the probabilities'
-- unnormalized masses for agreeing/disagreeing with this edge deleted.
theorem retained_edge (a b q : ℝ) (hb : 0 ≤ b) (ha : b ≤ a) (hp : 0<a)
    (hq : 0≤q) : 1-(a-q*b)/(a+q*b) ≤ 2*q/(1+q) := by
  have h : 0<a+q*b := add_pos_of_pos_of_nonneg hp (mul_nonneg hq hb)
  have h' : 0<1+q := by linarith
  rw [show 1-(a-q*b)/(a+q*b)=2*q*b/(a+q*b) by field_simp; ring]
  apply (div_le_div_iff h h').2
  linarith only [mul_nonneg hq (sub_nonneg.mpr ha)]

-- All surviving histories have the same strength on the distinguished edge.
open scoped BigOperators
theorem stopping {I : Type} [Fintype I] (w c : I → ℝ) (e : ℝ)
    (hw : ∀ i,0≤w i) (h1 : ∀ i,c i≤1) (he : ∀ i,1-c i≤e) :
    0 ≤ (∑ i,w i) - (∑ i,w i*c i) ∧
    (∑ i,w i) - (∑ i,w i*c i) ≤ e*(∑ i,w i) := by
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  constructor
  · apply Finset.sum_nonneg; intro i _
    linarith only [mul_nonneg (hw i) (sub_nonneg.mpr (h1 i))]
  · apply Finset.sum_le_sum; intro i _
    linarith only [mul_le_mul_of_nonneg_left (he i) (hw i)]

theorem undo_test (k x y : ℝ) (hk : 0≤k) (hK : k<1) (_hx : 0≤x) (hX : x≤1)
    (hy : x≤y) (hY : y≤1) :
    (y-k)/(1-k*y)-(x-k)/(1-k*x) ≤ ((1+k)/(1-k))*(y-x) := by
  have d (t : ℝ) (ht : t≤1) : 0<1-k*t := by linarith only [mul_le_mul_of_nonneg_left ht hk,hK]
  have lower (t : ℝ) (ht : t≤1) : 1-k≤1-k*t := by linarith only [mul_le_mul_of_nonneg_left ht hk]
  have prod := mul_le_mul (lower x hX) (lower y hY) (sub_nonneg.mpr hK.le) (d x hX).le
  have diff : (y-k)/(1-k*y)-(x-k)/(1-k*x) =
      (1+k)*(1-k)*(y-x)/((1-k*x)*(1-k*y)) := by
    field_simp [ne_of_gt (d x hX),ne_of_gt (d y hY)]; ring
  rw [diff,div_le_iff (mul_pos (d x hX) (d y hY))]
  have fac : 0≤(1+k)/(1-k)*(y-x) := mul_nonneg (div_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hy)
  calc
    _ = ((1+k)/(1-k)*(y-x))*((1-k)*(1-k)) := by field_simp [ne_of_gt (sub_pos.mpr hK)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left prod fac
-- s' is the probability of one more successful refinement from a surviving state.
noncomputable def next (x : ℝ) := (1+x^2)/2
theorem newton_gap (x : ℝ) : next x-x=(1-x)^2/2 := by unfold next; ring
theorem improvement (x w : ℝ) (h1 : x≤1) (he : 1-w≤(1+w)*x) :
    next x-x ≤ w*(1-next x) := by
  have h := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr he)
  unfold next
  linarith only [h]

theorem extrapolate {I : Type} [Fintype I] (p c : I → ℝ) (w : ℝ)
    (hp : ∀ i,0≤p i) (h1 : ∀ i,c i≤1) (he : ∀ i,1-w≤(1+w)*c i) :
    let s := ∑ i,p i
    let t := ∑ i,p i*next (c i)
    let C := ∑ i,p i*c i
    t-w*(s-t) ≤ C ∧ C≤t := by
  dsimp only
  constructor
  · have upper := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (improvement (c i) w (h1 i) (he i)) (hp i))
    have comm (i : I) : p i*(w*(1-next (c i))) = w*p i-w*(p i*next (c i)) := by ring
    simp_rw [comm] at upper
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum] at upper
    linarith only [upper]
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by nlinarith only [newton_gap (c i),sq_nonneg (1-c i)]) (hp i)
end Survival129



