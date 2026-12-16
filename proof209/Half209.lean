import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring

namespace Return209
open Finset
open scoped BigOperators
variable {R : Type} [CommRing R]

def gap (n k : ℕ) := (n-k)+(k-n)
def half (z : R) (n k : ℕ) := z^(gap n k)+z^(n+k)

theorem twice (h : (2:R)=0) (x : R) : x+x=0 := by rw [←two_mul,h,zero_mul]

theorem boundary (h : (2:R)=0) (z : R) (k : ℕ) : half z 0 k=0 := by
  simp only [half,gap,Nat.zero_sub,Nat.sub_zero,zero_add,twice h]

theorem adj (h : (2:R)=0) {L z : R} (hl : L*(1+z^2)=z) (m : ℕ) :
    z^(m+1)+L*(z^m+z^(m+2))=0 := by
  calc
    _ = z^m*(z+L*(1+z^2)) := by ring
    _ = _ := by rw [hl,twice h,mul_zero]

theorem half_kernel (h : (2:R)=0) {L z : R} (hl : L*(1+z^2)=z)
    (n k : ℕ) (hn : 0<n) : half z n k + L*(half z (n-1) k+half z (n+1) k) =
    if n=k then 1 else 0 := by
  have hm : z^(n+k)+L*(z^(n-1+k)+z^(n+1+k))=0 := by
    have e := adj h hl (n-1+k)
    rw [show n-1+k+1=n+k by omega,show n-1+k+2=n+1+k by omega] at e
    exact e
  unfold half
  rw [add_add_add_comm (z^(gap (n-1) k)),mul_add,add_add_add_comm,hm,add_zero]
  rcases lt_trichotomy n k with lt|eq|gt
  · rw [if_neg (ne_of_lt lt),add_comm (z^(gap (n-1) k))]
    rw [show gap n k = (k-n-1)+1 by unfold gap; omega,
      show gap (n+1) k = k-n-1 by unfold gap; omega,
      show gap (n-1) k = (k-n-1)+2 by unfold gap; omega]
    exact adj h hl _
  · subst k
    rw [if_pos rfl,show gap n n=0 by unfold gap;omega,
      show gap (n-1) n=1 by unfold gap;omega,
      show gap (n+1) n=1 by unfold gap;omega,twice h,mul_zero,add_zero,pow_zero]
  · rw [if_neg (ne_of_gt gt)]
    rw [show gap n k = (n-k-1)+1 by unfold gap; omega,
      show gap (n-1) k = n-k-1 by unfold gap; omega,
      show gap (n+1) k = (n-k-1)+2 by unfold gap; omega]
    exact adj h hl _

/-- Truncate the direct term at k+n and the image term at n.
    The exponent of every cancelled pair is exactly k+2j+2. -/
theorem paired_tail (h : (2:R)=0) (z : R) (k n : ℕ) :
    (∑ i ∈ range (k+n), z^(i+1)*z^(gap (i+1) k)) +
    (∑ j ∈ range n, z^(j+1)*z^(j+1+k)) = (k:R)*z^k := by
  rw [sum_range_add,add_assoc,←sum_add_distrib]
  have vanish : ∀ j : ℕ, z^(k+j+1)*z^(gap (k+j+1) k)+z^(j+1)*z^(j+1+k) = 0 := by
    intro j
    rw [←pow_add,←pow_add,show k+j+1+gap (k+j+1) k=j+1+(j+1+k) by unfold gap;omega]
    exact twice h _
  rw [sum_eq_zero (fun j _ => vanish j),add_zero]
  calc
    _ = ∑ _i ∈ range k, z^k := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [←pow_add,show i+1+gap (i+1) k=k by unfold gap;omega]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

#print axioms boundary
#print axioms adj
#print axioms half_kernel
#print axioms paired_tail
end Return209
