import Corner180Mask
namespace Corner180
open Finset
open scoped BigOperators
section
variable {R : Type*} [Ring R] (K P : R)

/-- P selects the diagonal of a pair walk. Successive application
of K*(1-P) propagates a pair while rejecting all meetings. -/
def visits (n : ℕ) := P*K^n*P
def first (i : ℕ) := P*(K*(1-P))^i*K*P

theorem paths (n : ℕ) :
    K^n=(K*(1-P))^n+∑ i ∈ range n, (K*(1-P))^i*K*P*K^(n-1-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,add_mul,sum_mul,pow_succ, sum_range_succ]
    have aux : (∑ i ∈ range n, (K*(1-P))^i*K*P*K^(n-1-i)*K) =
        ∑ i ∈ range n, (K*(1-P))^i*K*P*K^(n+1-1-i) := by
      apply sum_congr rfl
      intro i hi
      have lt := mem_range.mp hi
      rw [mul_assoc,← pow_succ,show n-1-i+1=n+1-1-i by omega]
    rw [aux,show n+1-1-n=0 by omega,pow_zero,mul_one]
    rw [←add_assoc,add_right_comm, mul_sub K, mul_one, mul_sub, ←mul_assoc _ K P, sub_add_cancel]

theorem renewal (idem : P*P=P) (n : ℕ) :
    visits K P (n+1) = ∑ i ∈ range (n+1), first K P i * visits K P (n-i) := by
  have nohit : (K*(1-P))^(n+1)*P=0 := by
    have q : (1-P)*P=0 := by rw [sub_mul,one_mul,idem,sub_self]
    rw [pow_succ,mul_assoc,mul_assoc K,q,mul_zero,mul_zero]
  rw [visits,paths K P (n+1),mul_add,add_mul,mul_assoc P _ P,nohit,mul_zero,zero_add,
    mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [first,visits,Nat.add_sub_cancel]
  simp only [←mul_assoc]
  rw [mul_assoc _ P P, idem]

theorem inverse_rule {B A V : R} (split : B=1+A*B) (inv : B*V=1) :
    A=1-V := by
  have h := congrArg (fun x => x*V) split
  simp only [inv,add_mul,one_mul,mul_assoc,mul_one] at h
  exact eq_sub_of_add_eq' h.symm
end

#print axioms paths
#print axioms renewal
#print axioms inverse_rule
end Corner180
