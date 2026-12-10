import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace Defect144
open scoped BigOperators Matrix
noncomputable section

def plusBond (v q : ℚ) := (1+v)*(1+v*q)
def minusBond (v q : ℚ) := (1-v)*(1-v*q)

/-- Sum the actual two column-bond signs, with no insertion, an upper
insertion, a lower insertion, or both. q is the product of the two rung spins. -/
theorem local_spin_sum (v q : ℚ) (hq : q*q=1) :
    plusBond v q + minusBond v q=2*(1+v^2*q) ∧
    plusBond v q - minusBond v q=2*v*(1+q) ∧
    q*(plusBond v q - minusBond v q)=2*v*(1+q) ∧
    q*(plusBond v q + minusBond v q)=2*q*(1+v^2*q) := by
  simp only [plusBond,minusBond]
  refine ⟨by ring, by ring, ?_, by ring⟩
  calc
    _ = 2*v*(q+q*q) := by ring
    _ = _ := by rw [hq]; ring

def m00 (u w : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(1+u)*(1+w)/2, (1-u)*(1-w)/2;
     (1-u)*(1+w)/2, (1+u)*(1-w)/2]

theorem trace_det (u w : ℚ) :
    m00 u w 0 0 + m00 u w 1 1=1+u ∧
    m00 u w 0 0*m00 u w 1 1-m00 u w 0 1*m00 u w 1 0=u*(1-w^2) := by
  simp [m00,Matrix.of_apply]
  constructor <;> ring

theorem ladder_quadratic (u w : ℚ) :
    (m00 u w)^2 - (1+u) • m00 u w +
      (u*(1-w^2)) • (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two,Matrix.mul_apply,m00,Fin.sum_univ_succ,Matrix.one_apply] <;> ring

/-- Coefficients of the vacuum eigenvalue at orders two and four. -/
theorem vacuum_jet (u : ℚ) (hu : 1-u≠0) :
    (1-u)*(u/(1-u))=u ∧
    (1-u)*(-u^2/(1-u)^3)+(u/(1-u))^2=0 ∧
    -u^2/(1-u)^3-(u/(1-u))^2/2= -u^2*(3-u)/(2*(1-u)^3) := by
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Mat (I : Type*) := Matrix I I ℚ

/-- Genuine disjoint-interval subtraction: the vacuum cancels before summing
the gap. No number of gap steps is excluded, including a gap of length zero. -/
theorem gap_power (P Q M : Mat I) (γ : ℚ) (n : ℕ)
    (total : P+Q=1) (step : M=P+γ • Q)
    (pp : P*P=P) (pq : P*Q=0) (qp : Q*P=0) (qq : Q*Q=Q) :
    M^n=P+γ^n • Q := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [pow_succ,ih,step,pow_succ]
    rw [add_mul,mul_add,mul_add,pp,Matrix.mul_smul P γ Q,pq,
      Matrix.smul_mul (γ^n) Q P,qp,Matrix.smul_mul (γ^n) Q (γ • Q),
      Matrix.mul_smul Q γ Q,qq,smul_smul]
    simp only [smul_zero,add_zero,zero_add]

theorem gap_subtract (P Q M : Mat I) (γ : ℚ) (n : ℕ)
    (H : ∀ n : ℕ, M^n=P+γ^n • Q) :
    ∑ j∈ Finset.range n,(M^j-P)=(∑ j∈ Finset.range n, γ^j) • Q := by
  simp only [H,add_sub_cancel_left]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,add_smul]

/-- Each placement has a regular run on the left, a defect, and a regular
run on the right. Finite rectangular truncations factor without commutativity. -/
theorem sum_placements {R : Type*} [Semiring R] (a b : R) (M N : ℕ) :
    (∑ i∈Finset.range M,a^i)*b*(∑ j∈Finset.range N,a^j) =
      ∑ i∈Finset.range M,∑ j∈Finset.range N,a^i*b*a^j := by
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

#print axioms local_spin_sum
#print axioms trace_det
#print axioms ladder_quadratic
#print axioms vacuum_jet
#print axioms gap_power
#print axioms sum_placements
end
end Defect144
