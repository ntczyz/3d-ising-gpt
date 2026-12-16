import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Differentiate in q=exp(-2K). The exponent of q in the monomial
x^k R^j is 2(nk-j). The energy operator is -(2q/n) d/dq. -/
namespace Scale192
noncomputable section

theorem exponent (n k j K : ℝ) :
    (-2*K)*(2*n*k)+4*K*j=4*(j-n*k)*K := by ring

theorem derivative (m : ℕ) (k v q : ℝ) :
    HasDerivAt (fun x : ℝ => (v/k)*x^m) ((v/k)*((m:ℝ)*q^(m-1))) q := by
  exact (hasDerivAt_pow m q).const_mul (v/k)

theorem factor (m : ℕ) (q : ℝ) :
    q*((m:ℝ)*q^(m-1))=m*q^m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

theorem scale (n k j : ℕ) (h : j≤n*k) (v q : ℝ) :
    let m := 2*(n*k-j)
    (-2*q/n)*((v/k)*((m:ℝ)*q^(m-1))) =
    (4*((j:ℝ)-n*k)*v/(n*k))*q^m := by
  dsimp only
  let m := 2*(n*k-j)
  have e : (m:ℝ) = 2*((n:ℝ)*k-j) := by
    rw [show m=2*(n*k-j) from rfl,Nat.cast_mul,Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat]
  change (-2*q/n)*(v/k*((m:ℝ)*q^(m-1))) = _
  calc
    _ = (-2/n)*(v/k)*(q*((m:ℝ)*q^(m-1))) := by ring
    _ = _ := by rw [factor,e]; ring

theorem pair (p h : ℝ) :
    (1-p-h)+(p-h)-h-h = 1-4*h := by ring

theorem single (n : ℝ) (p : n≠0) : 4*(0-n*1)*1/(n*1)= -4 := by
  field_simp

#print axioms exponent
#print axioms derivative
#print axioms factor
#print axioms scale
#print axioms single
end
end Scale192
