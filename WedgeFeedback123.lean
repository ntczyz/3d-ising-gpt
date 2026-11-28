import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace WedgeFeedback123
open Finset BigOperators

-- Universal order-one insertion law; no commutativity between the operators.
def ins {R : Type*} [Semiring R] (A B : R) (n : ℕ) : R :=
  ∑ j∈range n,A^j*B*A^(n-1-j)
theorem insert_succ {R : Type*} [Semiring R] (A B : R) (n : ℕ) :
    ins A B (n+1)=ins A B n*A+A^n*B := by
  unfold ins
  rw [sum_range_succ,sum_mul]
  simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  rw [show n-j=n-1-j+1 by omega,pow_succ,mul_assoc]
  simp only [mul_assoc]

theorem projected_wedge {F : Type*} [CommRing F] (m1 m2 H1 H2 : F) :
    m1*H2-m2*H1 = m1*(H2-m2)-m2*(H1-m1) := by ring

-- Inverting R_n^2 subtracts 2ns*p after n-1 vacuum contributions.
theorem normalization (n s p q u : ℚ) :
    q+(n-1)*s*p-u-2*n*s*p=q-(n+1)*s*p-u := by ring

-- Resolvent coefficients at every grade. Multiplying by d^(r+1)
-- cancels all d denominators in each convolution term (d is scalar).
theorem common_den {F : Type*} [Field F] (d x y : F) (hd : d≠0)
    (r j : ℕ) (hj : 1≤j) (hr : j≤r) :
    d^(r+1)*((x/d)*(y/d^(r-j+1)))=d^(j-1)*x*y := by
  have e : r+1=(j-1)+((r-j+1)+1) := by omega
  conv_lhs => rw [e,pow_add,pow_succ]
  field_simp [hd]; ring

-- Polynomial (division-free) update for cleared coefficients of N(z)/D(z).
theorem numerator_update {F : Type*} [CommRing F] (r : ℕ) (d v : F)
    (N : F) (b u : ℕ → F)
    (eqn : d*v+ (∑ k∈range r,b (k+1)*u (r-1-k))=N) :
    d^(r+1)*v=d^r*N-
      ∑ k∈range r,b (k+1)*d^k*(d^(r-k)*u (r-1-k)) := by
  rw [←eqn,mul_add,mul_sum]
  have h : (∑ k∈range r, d^r*(b (k+1)*u (r-1-k))) =
      ∑ k∈range r,b (k+1)*d^k*(d^(r-k)*u (r-1-k)) := by
    apply sum_congr rfl
    intro k hk
    have he : k+(r-k)=r := by have := mem_range.mp hk; omega
    calc
      _ = b (k+1)*d^(k+(r-k))*u (r-1-k) := by rw [he]; ring
      _ = _ := by rw [pow_add]; ring
  rw [h]
  ring

end WedgeFeedback123


