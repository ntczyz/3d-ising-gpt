import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace OctaBlocks22
open scoped BigOperators
-- The Fourier sum over the edge-subsets of a spanning forest at a fixed overlap.
def subsetSum : List ℝ → ℝ
  | [] => 1
  | x::xs => subsetSum xs + x*subsetSum xs
theorem projector (r : List ℝ) : subsetSum r = (r.map (fun x => 1+x)).prod := by
  induction r with
  | nil => rfl
  | cons x xs ih => simp [subsetSum,ih]; ring
theorem projector_nonneg (r : List ℝ) (h : ∀ x∈r, -1 ≤ x) : 0≤subsetSum r := by
  induction r with
  | nil => simp [subsetSum]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [subsetSum]
    nlinarith [mul_nonneg (show 0≤1+x by linarith) ht]
theorem coset_domination {ι : Type*} (s : Finset ι) (mass char : ι → ℝ)
    (r : ι → List ℝ) (hm : ∀ i∈s, 0≤mass i) (hc : ∀ i∈s, char i ≤ 1)
    (hr : ∀ i∈s, ∀ x∈r i, -1≤x) :
    ∑ i ∈ s, char i * (mass i * subsetSum (r i)) ≤
    ∑ i ∈ s, mass i * subsetSum (r i) := by
  apply Finset.sum_le_sum
  intro i hi
  have hz := mul_nonneg (hm i hi) (projector_nonneg (r i) (hr i hi))
  simpa using mul_le_mul_of_nonneg_right (hc i hi) hz
theorem chain (u : ℝ) (z : ℕ → ℝ) (step : ∀ i, (1+u^2)*z i ≤ z (i+1) ∧ z (i+1) ≤ 2*z i)
    (m : ℕ) :
    (1+u^2)^m*z 0 ≤ z m ∧ z m ≤ 2^m*z 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    constructor
    · calc
        _ = (1+u^2)*((1+u^2)^m*z 0) := by ring
        _ ≤ (1+u^2)*z m := mul_le_mul_of_nonneg_left ih.1 (by positivity)
        _ ≤ _ := (step m).1
    · calc
        _ ≤ 2*z m := (step m).2
        _ ≤ 2*(2^m*z 0) := by linarith [ih.2]
        _ = _ := by ring
theorem dimensions (R : ℕ) :
    (1+2*R*(R+1))-(R^2+1)=R^2+2*R := by
  have h : 1+2*R*(R+1)=(R^2+1)+(R^2+2*R) := by ring
  omega
end OctaBlocks22
