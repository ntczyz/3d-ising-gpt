import Kernel196
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace Cubic196
open Kernel196 Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def old (x : ℝ) : ℕ → ℝ
  | 1 => (4)*x^3
  | 2 => (20)*x^5 + (-28)*x^6
  | 3 => (140)*x^7 + (-384)*x^8 + (256)*x^9
  | 4 => (32)*x^8 + (996)*x^9 + (-4380)*x^10 + (5940)*x^11 + (-2604)*x^12
  | 5 => (640)*x^10 + (6248)*x^11 + (-44864)*x^12 + (95888)*x^13 + (-86016)*x^14 + (28124)*x^15
  | 6 => (264)*x^11 + (7936)*x^12 + (27300)*x^13 + (-413364)*x^14 + (1291480)*x^15 + (-1807744)*x^16 + (1209720)*x^17 + (-315616)*x^18
  | 7 => (128)*x^12 + (6552)*x^13 + (72576)*x^14 + (-27200)*x^15 + (-3357440)*x^16 + (15292112)*x^17 + (-30285696)*x^18 + (31414220)*x^19 + (-16752960)*x^20 + (3637736)*x^21
  | 8 => (16)*x^12 + (5712)*x^14 + (92440)*x^15 + (477792)*x^16 + (-2405228)*x^17 + (-22741980)*x^18 + (161950148)*x^19 + (-436324140)*x^20 + (630614180)*x^21 + (-518809148)*x^22 + (229901468)*x^23 + (-42761292)*x^24
  | _ => 0

def term (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range (n+1),old x k*(ballot n k:ℝ)

theorem row1 (x : ℝ) : term 1 x =
      4*x^3*(1-x)^0 := by
  norm_num [term,sum_range_succ,old,ballot]
theorem pos1 (x : ℝ) (h : 0≤x) (_u : x≤1) : 0≤term 1 x := by
  rw [row1]
  positivity
#print axioms row1
#print axioms pos1

theorem row2 (x : ℝ) : term 2 x =
      8*x^3*(1-x)^3 +
      24*x^4*(1-x)^2 +
      44*x^5*(1-x)^1 := by
  norm_num [term,sum_range_succ,old,ballot]
  ring
theorem pos2 (x : ℝ) (h : 0≤x) (u : x≤1) : 0≤term 2 x := by
  have hp := sub_nonneg.mpr u
  rw [row2]
  positivity
#print axioms row2
#print axioms pos2

theorem row3 (x : ℝ) : term 3 x =
      20*x^3*(1-x)^6 +
      120*x^4*(1-x)^5 +
      380*x^5*(1-x)^4 +
      608*x^6*(1-x)^3 +
      584*x^7*(1-x)^2 := by
  norm_num [term,sum_range_succ,old,ballot]
  ring
theorem pos3 (x : ℝ) (h : 0≤x) (u : x≤1) : 0≤term 3 x := by
  have hp := sub_nonneg.mpr u
  rw [row3]
  positivity
#print axioms row3
#print axioms pos3

theorem row4 (x : ℝ) : term 4 x =
      56*x^3*(1-x)^9 +
      504*x^4*(1-x)^8 +
      2296*x^5*(1-x)^7 +
      6272*x^6*(1-x)^6 +
      11424*x^7*(1-x)^5 +
      12904*x^8*(1-x)^4 +
      8508*x^9*(1-x)^3 := by
  norm_num [term,sum_range_succ,old,ballot]
  ring
theorem pos4 (x : ℝ) (h : 0≤x) (u : x≤1) : 0≤term 4 x := by
  have hp := sub_nonneg.mpr u
  rw [row4]
  positivity
#print axioms row4
#print axioms pos4

theorem row5 (x : ℝ) : term 5 x =
      168*x^3*(1-x)^12 +
      2016*x^4*(1-x)^11 +
      12048*x^5*(1-x)^10 +
      45216*x^6*(1-x)^9 +
      118044*x^7*(1-x)^8 +
      220000*x^8*(1-x)^7 +
      293872*x^9*(1-x)^6 +
      259840*x^10*(1-x)^5 +
      131064*x^11*(1-x)^4 := by
  norm_num [term,sum_range_succ,old,ballot]
  ring
theorem pos5 (x : ℝ) (h : 0≤x) (u : x≤1) : 0≤term 5 x := by
  have hp := sub_nonneg.mpr u
  rw [row5]
  positivity
#print axioms row5
#print axioms pos5

theorem row6 (x : ℝ) : term 6 x =
      528*x^3*(1-x)^15 +
      7920*x^4*(1-x)^14 +
      58740*x^5*(1-x)^13 +
      278520*x^6*(1-x)^12 +
      938080*x^7*(1-x)^11 +
      2353032*x^8*(1-x)^10 +
      4496404*x^9*(1-x)^9 +
      6522976*x^10*(1-x)^8 +
      7008568*x^11*(1-x)^7 +
      5119784*x^12*(1-x)^6 +
      2095528*x^13*(1-x)^5 := by
  norm_num [term,sum_range_succ,old,ballot]
  ring
theorem pos6 (x : ℝ) (h : 0≤x) (u : x≤1) : 0≤term 6 x := by
  have hp := sub_nonneg.mpr u
  rw [row6]
  positivity
#print axioms row6
#print axioms pos6

theorem row7 (x : ℝ) : term 7 x =
      1716*x^3*(1-x)^18 +
      30888*x^4*(1-x)^17 +
      273988*x^5*(1-x)^16 +
      1567280*x^6*(1-x)^15 +
      6443580*x^7*(1-x)^14 +
      20110168*x^8*(1-x)^13 +
      49116756*x^9*(1-x)^12 +
      95184128*x^10*(1-x)^11 +
      146515820*x^11*(1-x)^10 +
      176363048*x^12*(1-x)^9 +
      159944572*x^13*(1-x)^8 +
      99809280*x^14*(1-x)^7 +
      34406096*x^15*(1-x)^6 := by
  norm_num [term,sum_range_succ,old,ballot]
  ring
theorem pos7 (x : ℝ) (h : 0≤x) (u : x≤1) : 0≤term 7 x := by
  have hp := sub_nonneg.mpr u
  rw [row7]
  positivity
#print axioms row7
#print axioms pos7

theorem row8 (x : ℝ) : term 8 x =
      5720*x^3*(1-x)^21 +
      120120*x^4*(1-x)^20 +
      1241240*x^5*(1-x)^19 +
      8312304*x^6*(1-x)^18 +
      40301352*x^7*(1-x)^17 +
      149917040*x^8*(1-x)^16 +
      442758680*x^9*(1-x)^15 +
      1059251840*x^10*(1-x)^14 +
      2074041552*x^11*(1-x)^13 +
      3327972384*x^12*(1-x)^12 +
      4339887504*x^13*(1-x)^11 +
      4498559152*x^14*(1-x)^10 +
      3546869960*x^15*(1-x)^9 +
      1934472224*x^16*(1-x)^8 +
      576260348*x^17*(1-x)^7 := by
  norm_num [term,sum_range_succ,old,ballot]
  ring
theorem pos8 (x : ℝ) (h : 0≤x) (u : x≤1) : 0≤term 8 x := by
  have hp := sub_nonneg.mpr u
  rw [row8]
  positivity
#print axioms row8
#print axioms pos8

end
end Cubic196
