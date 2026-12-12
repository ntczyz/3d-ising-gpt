import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring

/-! Exact time-domain elimination. The ring can be an endomorphism ring.
    Every summand has a specified first return to the observed space. -/
namespace PairMemory148
open Finset
open scoped BigOperators
section
variable {R : Type*} [Ring R]

theorem peel (T E Q : R) (hs : E+Q=1) (n : ℕ) :
    T^(n+1)*E = (∑ k ∈ range (n+1), (Q*T)^k * E * (T^(n+1-k)*E)) +
        (Q*T)^(n+1)*E := by
  have split (x : R) : E*x + Q*x = x := by rw [← add_mul,hs,one_mul]
  induction n with
  | zero =>
    simp only [Nat.zero_add,sum_range_one,Nat.sub_zero,pow_one,pow_zero,one_mul,mul_assoc]
    exact (split (T*E)).symm
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_zero,one_mul,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
    have step :
        (∑ k ∈ range (n+1), (Q*T)^(k+1)*E*(T^(n+1-k)*E)) =
        Q*T*(∑ k ∈ range (n+1), (Q*T)^k*E*(T^(n+1-k)*E)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_succ']
      simp only [mul_assoc]
    rw [step,add_comm _ (E*_ ),add_assoc (E*_ ),pow_succ' (Q*T) (n+1),
      mul_assoc (Q*T) ((Q*T)^(n+1)),← mul_add,← ih]
    rw [pow_succ' T (n+1),mul_assoc Q T,← mul_assoc T,split]

theorem projected_return (T E Q : R) (hs : E+Q=1) (he : E*E=E) (n : ℕ) :
    E*T^(n+1)*E = ∑ k ∈ range (n+1),
       (E*T*(Q*T)^k*E)*(E*T^(n-k)*E) := by
  cases n with
  | zero => simp [mul_assoc, he]
  | succ n =>
    rw [sum_range_succ,pow_succ' T (n+1),← mul_assoc E T,mul_assoc (E*T),peel T E Q hs,
        mul_add,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro k _
      simp only [← mul_assoc]
      rw [mul_assoc _ E E,he]
    · simp [mul_assoc,he]

-- Cut response of the inverse upper triangular covariance matrix.
theorem cut_inverse (L R' IL IR E : R) (hL : IL*L=1) (hR : R'*IR=1) :
    -(IL * (L * E * R') * IR) = -E := by
  rw [← mul_assoc,← mul_assoc,hL,one_mul,mul_assoc,hR,mul_one]

end

/-! A nearest layer letter advances one and costs ≥1.
    A return after r≥2 layers advances r and costs ≥2r+4. -/
def price : List ℕ → ℕ
  | [] => 0
  | k::l => (if k=0 then 1 else 2*k+6) + price l
def excess : List ℕ → ℕ
  | [] => 0
  | k::l => k + excess l

theorem lower (l : List ℕ) :
    (excess l = 0 ∨ 2*excess l + 6 ≤ price l) ∧
    (price l = 0 → l=[]) := by
  induction l with
  | nil => simp [excess,price]
  | cons k l ih =>
    simp only [excess,price]
    split <;> constructor
    · omega
    · intro h; omega
    · omega
    · intro h; omega

theorem first_exception (l : List ℕ) (n : ℕ)
    (short : n < excess l) (budget : price l ≤ 2*n+8) :
    l=[n+1] ∧ price l=2*n+8 := by
  have h := lower l
  cases l with
  | nil => simp [excess] at short
  | cons k l =>
    have h' := lower l
    simp only [excess,price] at short budget ⊢
    split at budget
    · omega
    · have e : price l=0 := by omega
      have ke : k=n+1 := by omega
      rw [h'.2 e,ke]
      simp [price]
      omega

def falling (k : ℕ) (x : ℤ) : ℤ := ∏ j ∈ range k, (x-(j:ℤ))

theorem short_zero (n skip k : ℕ) (enough : skip ≤ n) (miss : n < k+skip) :
    falling k ((n:ℤ)-skip) = 0 := by
  unfold falling
  apply prod_eq_zero (mem_range.mpr (show n-skip<k by omega))
  omega

theorem unique_sign (n : ℕ) : falling 1 ((n:ℤ)-(n+1:ℕ)) = -1 := by
  simp [falling]

#print axioms projected_return
#print axioms cut_inverse
#print axioms first_exception
#print axioms short_zero
#print axioms unique_sign
end PairMemory148
