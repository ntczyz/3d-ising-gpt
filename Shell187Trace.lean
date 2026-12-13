import Shell187Local
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Jet187
open Matrix Finset
open scoped BigOperators
noncomputable section

/-- T is symmetric, B represents T inverse, C is the root observable.
    n is the number of remaining transfer factors. The identity does not need
    conditional independence or a rank-one approximation to P. -/
theorem trace_form {I : Type*} [Fintype I] [DecidableEq I]
    (T B C : Matrix I I ℝ) (t : Tᵀ = T) (b : Bᵀ = B) (c : Cᵀ = C) (n : ℕ) :
    trace (T^(n+2)*C*B^2*C*T^2) =
      trace (T^n * ((B*C*T)*T)ᵀ * ((B*C*T)*T)) := by
  rw [transpose_mul,transpose_mul,transpose_mul,t,b,c,pow_succ,pow_succ,sq,sq]
  simp only [mul_assoc]

theorem product_insert {I : Type*} [Fintype I]
    (T : Matrix I I ℝ) (sign : I → ℝ) (h : ∀ i, sign i ^ 2 = 1)
    (g : I → I → ℝ) (U : Matrix I I ℝ)
    (kern : ∀ i j, U i j = sign i * T i j * g i j) (i j : I) :
    (Uᵀ * U) i j = ∑ k, T k i * T k j * g k i * g k j := by
  rw [mul_apply]
  apply sum_congr rfl
  intro k _
  rw [transpose_apply,kern,kern]
  calc
    _ = sign k ^ 2 * (T k i * T k j * g k i * g k j) := by ring
    _ = _ := by rw [h,one_mul]

#print axioms trace_form
#print axioms product_insert
end
end Jet187
