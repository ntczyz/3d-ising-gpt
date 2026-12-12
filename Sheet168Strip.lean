import Sheet168
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
open Gate165 Finset Classical
noncomputable section
namespace Sheet168

def small (a b : ℝ) : Matrix Bool Bool ℝ := fun i j =>
  (if i then 1-a^2 else 1+a^2) * (if i=j then 1 else b^2)

def tr (u : Matrix Bool Bool ℝ) := (u false false + u true true)/2
def delta (a b : ℝ) := a^4 + b^4 - a^4*b^4
def strip (a b : ℝ) (n : ℕ) := tr ((small a b)^n)

theorem multiply (u : Matrix Bool Bool ℝ) (a b : ℝ) :
    tr ((u * small a b) * small a b) + (1-delta a b)*tr u = 2*tr (u * small a b) := by
  simp [tr,Matrix.mul_apply,Fintype.sum_bool,small,delta]
  ring

theorem recurrence (a b : ℝ) (n : ℕ) :
    strip a b (n+2) + (1-delta a b)*strip a b n = 2*strip a b (n+1) := by
  unfold strip
  rw [pow_succ,pow_succ]
  exact multiply _ _ _

theorem closed (a b s : ℝ) (h : s^2=delta a b) (n : ℕ) :
    strip a b n = ((1+s)^n+(1-s)^n)/2 := by
  have next (m : ℕ) :
      strip a b m = ((1+s)^m+(1-s)^m)/2 ∧
      strip a b (m+1) = ((1+s)^(m+1)+(1-s)^(m+1))/2 := by
    induction m with
    | zero =>
      constructor <;> norm_num [strip,tr,small,Matrix.one_apply]
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      have l := recurrence a b k
      rw [ih.1,ih.2,←h] at l
      rw [eq_sub_of_add_eq l]
      simp only [pow_succ]
      ring
  exact (next n).1

theorem exact_strip {a : ℝ} (g : a^2≤1) (n : ℕ) :
    strip a (1-a^2) n =
      ((1+Real.sqrt (delta a (1-a^2)))^n+(1-Real.sqrt (delta a (1-a^2)))^n)/2 := by
  apply closed
  apply Real.sq_sqrt
  have h : 0 ≤ (1-a^4)*(1-a^2)^4 :=
    mul_nonneg (by nlinarith [sq_nonneg a,mul_nonneg (sq_nonneg a) (sub_nonneg.mpr g)])
      (by positivity)
  unfold delta
  nlinarith only [h,show 0 ≤ a^4 by positivity]

#print axioms recurrence
#print axioms exact_strip
end Sheet168


