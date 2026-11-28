import LexThermo130
import RectMono130
import RealJetValue130
import Holomorphic130
import CofinalBox130

namespace CubicBranch130
open scoped BigOperators
open JetDisk130 LexThermo130 RectGas130 RectMono130 LimitWall130 Filter
noncomputable section

def boxes (l : Nat) : Box := ⟨dimX l,dim l,dim l,mark l⟩
abbrev localCorr (w : ℝ) (l : Nat) := centerCorr l w
abbrev infiniteCorr := centerLimit

theorem real_box (w : ℝ) (hw : |w|≤radius) (l : Nat) :
    (∑' k : Nat,(row (boxes l) k:ℝ)*w^k)=1-localCorr w l := by
  simpa only [IntegerWall130.coefficient_integer,boxes,row,localCorr,centerCorr,freeCorr] using
    RealJetValue130.free_spin_value (dimX l) (dim l) (dim l) (mark l) (mark_valid l) w hw

theorem ordered_boxes : ordered boxes := by
  intro l w hw hr
  have h : |w|≤radius := (abs_of_pos hw).trans_le hr.le
  rw [real_box w h,real_box w h]
  exact sub_le_sub_left (center_mono hw (hr.le.trans (by norm_num)) (Nat.le_succ l)) _

def coeff : Nat → ℤ := Classical.choose (stabilizes boxes ordered_boxes)
theorem stable : Stable (fun l => row (boxes l)) coeff :=
  Classical.choose_spec (stabilizes boxes ordered_boxes)

theorem absolute_budget : Budget (fun k => (coeff k:ℂ)) radius (2/25) :=
  budget_limit (LexStable130.stable_map stable (Int.cast (R:=ℂ))) (fun l => complex_budget (boxes l))

theorem absolute_complex (z : ℂ) (hz : ‖z‖≤radius) :
    Summable (fun k => ‖(coeff k:ℂ)*z^k‖) :=
  absolute (by norm_num : 0<radius) absolute_budget z hz

theorem analytic (z : ℂ) (hz : ‖z‖<radius) :
    AnalyticAt ℂ (fun w : ℂ => 1-∑' k : Nat,(coeff k:ℂ)*w^k) z :=
  analyticAt_const.sub (Holomorphic130.analytic _ absolute_budget z hz)

theorem cutoff (z : ℂ) (hz : ‖z‖≤radius) (n : Nat) :
    ‖(∑' k : Nat,(coeff k:ℂ)*z^k)-∑ k ∈ Finset.range n,(coeff k:ℂ)*z^k‖≤
       (‖z‖/radius)^n*(2/25) := remainder (by norm_num) absolute_budget z hz n

theorem real_branch (w : ℝ) (hw : 0<w) (small : w<radius) :
    infiniteCorr w=1-∑' k : Nat,(coeff k:ℝ)*w^k := by
  have h : |w|≤radius := (abs_of_pos hw).trans_le small.le
  have lim := center_tendsto hw (small.le.trans (by norm_num))
  have actual : Tendsto (fun l => ∑' k : Nat,(row (boxes l) k:ℝ)*w^k) atTop (nhds (1-infiniteCorr w)) := by
    simp_rw [real_box w h]
    exact tendsto_const_nhds.sub lim
  have val := physical_value (by norm_num : 0<radius)
    (LexStable130.stable_map stable (Int.cast (R:=ℝ))) (fun l => budget (boxes l)) w _
    (by rwa [Real.norm_eq_abs,abs_of_pos hw]) actual
  linarith only [val]

theorem cubic_ising (K : ℝ) (hw : Real.exp (-2*K)<radius) :
    FreeState105.correlation K 1=1-∑' k : Nat,(coeff k:ℝ)*Real.exp (-2*K)^k := by
  let w := Real.exp (-2*K)
  have coupl : coupling w=K := by simp [coupling,w]
  have identifies := CofinalBox130.true_limit (Real.exp_pos (-2*K)) (hw.le.trans (by norm_num))
  change centerLimit w=FreeState105.correlation (coupling w) 1 at identifies
  rw [coupl] at identifies
  exact identifies.symm.trans (real_branch w (Real.exp_pos _) hw)

def complexSpin (x y z : Nat) (a : Bond) (w : ℂ) :=
  (∑ s : vertices x y z → Bool,observable x y z (fun _ => w) a s)/
  (∑ s : vertices x y z → Bool,spinWt x y z (fun _ => w) s)

theorem complex_box (w : ℂ) (hw : ‖w‖≤radius) (l : Nat) :
    (∑' k : Nat,(row (boxes l) k:ℂ)*w^k)=
      1-complexSpin (dimX l) (dim l) (dim l) (mark l) w := by
  let x := dimX l
  let y := dim l
  let a := mark l
  have idn := RealJetValue130.complex_value x y y (sites x y y) a w hw
  simp only [IntegerWall130.coefficient_integer,Complex.ofReal_intCast] at idn
  change (∑' k : Nat,((PowerSeries.coeff ℤ k (IntegerWall130.defect (grid x y y) (sites x y y) a):ℤ):ℂ)*w^k)=_
  rw [idn]
  change _ = 1-complexSpin x y y a w
  simp only [complexSpin,observable_eq (fun _ => w) (mark_valid l),spinWt,signed_free,physical]
  have nz := DiskGas130.zero_free (grid x y y) (fun _ => w) cap (by norm_num)
    (RectGas130.budget x y y _ (fun _ => hw)) (sites x y y)
  field_simp [nz]
  ring

theorem complex_branch (w : ℂ) (hw : ‖w‖<radius) :
    Tendsto (fun l => complexSpin (dimX l) (dim l) (dim l) (mark l) w) atTop
      (nhds (1-∑' k : Nat,(coeff k:ℂ)*w^k)) := by
  have lim := limit_value (by norm_num : 0<radius)
    (LexStable130.stable_map stable (Int.cast (R:=ℂ))) (fun l => complex_budget (boxes l)) w hw
  change Tendsto (fun l => ∑' k : Nat,(row (boxes l) k:ℂ)*w^k) _ _ at lim
  simp_rw [complex_box w hw.le] at lim
  have t := (tendsto_const_nhds (x:=(1:ℂ))).sub lim
  simpa only [sub_sub_cancel] using t
end
end CubicBranch130
