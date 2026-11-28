import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace PlanarModes99
open BigOperators

section Ordered
variable {A : Type*} [Ring A]

-- Only S must commute with G. J and H·Ht remain in their original order.
theorem central_piece (G S : A) (hs : Commute G S) (j k l : ℕ) :
    G^j*(S*G^k)*G^l = S*G^(j+k+l) := by
  rw [pow_add,pow_add,← mul_assoc (G^j) S, (hs.pow_left j).eq]
  simp only [mul_assoc]

theorem endpoint_left (G S : A) (d : ℕ) : (S*G)*G^d=S*G^(d+1) := by
  rw [mul_assoc, ← pow_succ']

theorem endpoint_right (G S : A) (hs : Commute G S) (d : ℕ) :
    G^d*(S*G)=S*G^(d+1) := by
  rw [← mul_assoc, (hs.pow_left d).eq, mul_assoc, ← pow_succ]

def insertions (G W : A) (d : ℕ) : A :=
  ∑ j∈Finset.range d, G^j*W*G^(d-1-j)

theorem bubble_subtraction (G S J H Ht : A) (hs : Commute G S) (d : ℕ) :
    insertions G (H*Ht-S*G^2) d + (J-S*G)*G^d + G^d*(J-S*G) =
      insertions G (H*Ht) d + J*G^d + G^d*J - (d+2) • (S*G^(d+1)) := by
  have split : insertions G (H*Ht-S*G^2) d =
      insertions G (H*Ht) d - d • (S*G^(d+1)) := by
    unfold insertions
    simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
    congr 1
    calc
      _ = ∑ _j∈Finset.range d, S*G^(d+1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have bound := Finset.mem_range.mp hj
        rw [central_piece G S hs]
        congr 2
        omega
      _ = _ := by simp
  rw [split,sub_mul,mul_sub,endpoint_left,endpoint_right G S hs]
  simp only [add_nsmul,two_nsmul]
  abel
end Ordered

section Fourier
variable {R : Type*} [CommRing R]

theorem scalar_mode (g Jc W : R) (d : ℕ) (pos : 1≤d) :
    insertions g W d + Jc*g^d + g^d*Jc =
      2*Jc*g^d + (d:R)*W*g^(d-1) := by
  have sum : insertions g W d = (d:R)*W*g^(d-1) := by
    unfold insertions
    calc
      _ = ∑ _j∈Finset.range d, W*g^(d-1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have bound := Finset.mem_range.mp hj
        calc
          g^j * W * g^(d-1-j) = W*(g^j*g^(d-1-j)) := by ring
          _ = W*g^(d-1) := by
            rw [←pow_add]
            congr 2
            omega
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  rw [sum]
  ring

end Fourier
end PlanarModes99
