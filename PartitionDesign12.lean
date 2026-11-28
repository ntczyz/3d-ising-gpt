import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
namespace PartitionDesign12
open scoped BigOperators
noncomputable def run {ι : Type*} [Fintype ι] (M : Bool → ι → ι → ℝ) :
    List Bool → (ι → ℝ) → ι → ℝ
  | [],v => v
  | a::as,v => fun i => ∑ j, M a i j*run M as v j
theorem lower {ι : Type*} [Fintype ι] (M : Bool → ι → ι → ℝ)
    (v : ι → ℝ) (w : Bool → ℝ) (hw : ∀ a, 0≤w a) (hm : ∀ a i j, 0≤M a i j)
    (h : ∀ a i, w a*v i ≤ ∑ j,M a i j*v j) (word : List Bool) (i : ι) :
    (word.map w).prod*v i ≤ run M word v i := by
  induction word generalizing i with
  | nil => simp [run]
  | cons a as ih =>
    have all_nonneg (bs : List Bool) : 0 ≤ (bs.map w).prod := by
      induction bs with
      | nil => simp
      | cons c cs ihc => simpa only [List.map_cons,List.prod_cons] using mul_nonneg (hw c) ihc
    have hp := all_nonneg as
    simp only [List.map_cons,List.prod_cons,run]
    calc
      _ = (as.map w).prod*(w a*v i) := by ring
      _ ≤ (as.map w).prod*∑ j,M a i j*v j := mul_le_mul_of_nonneg_left (h a i) hp
      _ = ∑ j,M a i j*((as.map w).prod*v j) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hm a i j)
end PartitionDesign12
