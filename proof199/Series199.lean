import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Series199
open PowerSeries Finset
noncomputable section
abbrev S := PowerSeries ℝ

def NN (f : S) : Prop := ∀ n,0≤coeff ℝ n f

theorem con {a : ℝ} (ha : 0≤a) : NN (C ℝ a) := by
  intro n
  rw [coeff_C]
  split_ifs <;> simp [ha]

theorem one : NN 1 := by simpa using con (by norm_num : (0:ℝ)≤1)
theorem x : NN X := by
  intro n
  rw [coeff_X]; split_ifs <;> norm_num
theorem add {f g : S} (hf : NN f) (hg : NN g) : NN (f+g) := by
  intro n
  rw [map_add]; exact add_nonneg (hf n) (hg n)
theorem mul {f g : S} (hf : NN f) (hg : NN g) : NN (f*g) := by
  intro n
  rw [coeff_mul]
  exact sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)
theorem pow {f : S} (h : NN f) (n : ℕ) : NN (f^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ];exact mul ih h

/-- No convergence assumption: at positive degree p.1 only lower degrees of f occur. -/
theorem divide {f g v : S} (h : (1-v)*f=g) (hv : NN v)
    (hv0 : constantCoeff ℝ v=0) (hg : NN g) : NN f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e : f=g+v*f := by rw [←h];ring
    have hp : 0≤coeff ℝ n (v*f) := by
      rw [coeff_mul]
      apply sum_nonneg
      intro p hmem
      have d : p.1+p.2=n := mem_antidiagonal.mp hmem
      by_cases hz : p.1=0
      · simp [hz,hv0]
      · exact mul_nonneg (hv _) (ih _ (by omega))
    exact (congrArg (coeff ℝ n) e).symm ▸ (by rw [map_add];exact add_nonneg (hg _) hp :
      0≤coeff ℝ n (g+v*f))

theorem divideX {f g v : S} (h : (1-X*v)*f=g) (hv : NN v) (hg : NN g) : NN f :=
  divide h (mul x hv) (by simp) hg

#print axioms mul
#print axioms pow
#print axioms divide
#print axioms divideX
end
end Series199
