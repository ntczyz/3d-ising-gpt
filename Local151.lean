import Tile148
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-! A local residual at a center with its exterior fixed. The two physical
    weights can be any positive numbers. Centers at mutual distance greater
    than the test radius factorize given the exterior. -/
open Finset Tile148 Real
open scoped BigOperators
noncomputable section
namespace Local151

def gap (w : Bool → ℝ) (test : ℝ) (s : Bool) :=
  ((spin s - (w false-w true)/(w false+w true))/2)*test

theorem centered {w : Bool → ℝ} (hw : ∀ s, 0<w s) (a : ℝ) :
    ∑ s, w s * gap w a s = 0 := by
  rw [Fintype.sum_bool]
  unfold gap spin
  simp only [Bool.false_eq_true,↓reduceIte]
  have z := add_pos (hw false) (hw true)
  field_simp
  ring

theorem bounded {w : Bool → ℝ} (hw : ∀ s, 0<w s)
    {a : ℝ} (ha : |a|≤1) (b : Bool) : |gap w a b| ≤ 1 := by
  have z := add_pos (hw false) (hw true)
  have r : |(w false-w true)/(w false+w true)|≤1 := by
    rw [abs_div,abs_of_pos z,div_le_one z,abs_le]
    constructor <;> linarith [hw false,hw true]
  have l : |spin b|=1 := by cases b <;> norm_num [spin]
  rw [gap,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ha).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_one (by norm_num : (0:ℝ)<2)]
  exact (abs_sub _ _).trans (by linarith)

theorem dominate {u a : ℝ} (hu : |u|≤1) (ha : |a|≤1) :
    exp (u*a) ≤ 1+u*a+u^2 := by
  have sm : |u*a|≤|u| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ha
  have g := (abs_le.mp (abs_exp_sub_one_sub_id_le (sm.trans hu))).2
  have e : (u*a)^2 ≤ u^2 := by simpa only [sq_abs] using pow_le_pow_left (abs_nonneg _) sm 2
  linarith

theorem one_site {w : Bool → ℝ} (hw : ∀ s, 0<w s)
    {a u : ℝ} (ha : |a|≤1) (hu : |u|≤1) :
    ∑ b, w b * exp (u * gap w a b - u^2) ≤ ∑ b, w b := by
  have e (b : Bool) : w b * exp (u * gap w a b - u^2) ≤
      (w b + u*(w b*gap w a b)/exp (u^2)) := by
    rw [exp_sub,←mul_div_assoc,add_div' _ _ _ (exp_pos _).ne']
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    have k := dominate hu (bounded hw ha b)
    have f := add_one_le_exp (u^2)
    nlinarith [mul_le_mul_of_nonneg_left k (hw b).le, mul_le_mul_of_nonneg_left f (hw b).le]
  refine (sum_le_sum (fun b _ => e b)).trans ?_
  rw [sum_add_distrib,←sum_div,←mul_sum,centered hw]
  simp

variable {I : Type*} [Fintype I] [DecidableEq I]
theorem independent (w : I → Bool → ℝ) (hw : ∀ i b, 0<w i b)
    (g : I → ℝ) (hg : ∀ i, |g i|≤1) {u : ℝ} (hu : |u|≤1) :
    ∑ s : Config I, (∏ i, w i (s i)) *
      exp (u * (∑ i, gap (w i) (g i) (s i)) - (Fintype.card I:ℝ)*u^2) ≤
        ∑ s : Config I, ∏ i, w i (s i) := by
  let f := fun (i : I) (b : Bool) => w i b * exp (u * gap (w i) (g i) b - u^2)
  have f0 := prod_univ_sum (fun _ : I => (univ : Finset Bool)) f
  have w0 := prod_univ_sum (fun _ : I => (univ : Finset Bool)) w
  rw [Fintype.piFinset_univ] at f0 w0
  have rhs : (∏ i, ∑ b, f i b) ≤ (∏ i, ∑ b, w i b) := by
    apply prod_le_prod
    · exact fun i _ => sum_nonneg fun b _ => (mul_pos (hw _ _) (exp_pos _)).le
    · exact fun i _ => one_site (hw i) (hg i) hu
  rw [f0,w0] at rhs
  refine le_trans (le_of_eq ?_) rhs
  apply sum_congr rfl
  intro s _
  simp only [f,prod_mul_distrib,←Real.exp_sum,sum_sub_distrib,←mul_sum,sum_const,
    card_univ,nsmul_eq_mul]

#print axioms centered
#print axioms independent
end Local151
