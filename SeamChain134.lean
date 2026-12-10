import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel

namespace SeamChain134
open scoped BigOperators
open Matrix

/-- Duhamel's telescoping expansion without a commutativity hypothesis. -/
theorem telescoping {A : Type*} [Ring A] (G B : A) (n : ℕ) :
    G^n - B^n = ∑ i ∈ Finset.range n, B^i * (G-B) * G^(n-1-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hsum : (∑ i ∈ Finset.range n, B^(i+1) * (G-B) * G^(n+1-1-(i+1))) =
        B * (G^n-B^n) := by
      rw [ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ', show n+1-1-(i+1) = n-1-i by omega]
      simp only [mul_assoc]
    rw [hsum]
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    rw [pow_succ' G, pow_succ' B, mul_sub, sub_mul]
    abel

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

def observe (c : I → R) : Matrix I I R →+ R where
  toFun G := c ⬝ᵥ (G *ᵥ c)
  map_zero' := by simp
  map_add' := by simp [Matrix.add_mulVec, dotProduct_add]

theorem rankOne (A B : Matrix I I R) (c : I → R) :
    observe c (A * vecMulVec c c * B) = observe c A * observe c B := by
  have hout (v : I → R) : vecMulVec c c *ᵥ v = (c ⬝ᵥ v) • c := by
    funext i
    change (∑ j, (c i * c j)*v j) = (∑ j, c j*v j)*c i
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro _ _
    ac_rfl
  simp only [observe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← mulVec_mulVec,
    hout, mulVec_smul, dotProduct_smul, smul_eq_mul]
  exact mul_comm _ _

/-- For raw pair correlation matrix G and c its single-seam column, the
rank-one cut produces exactly the ordered interval-renewal convolution.
Here moment length is exponent + 1. -/
theorem interval_renewal (G : Matrix I I R) (c : I → R) (n : ℕ) :
    let B := G - vecMulVec c c
    observe c (G^n) = observe c (B^n) + ∑ i ∈ Finset.range n,
      observe c (B^i) * observe c (G^(n-1-i)) := by
  dsimp only
  let B := G - vecMulVec c c
  change observe c (G^n) = observe c (B^n) + _
  have h := congrArg (observe c) (telescoping G B n)
  have hb : G-B = vecMulVec c c := sub_sub_cancel _ _
  rw [map_sub, map_sum] at h
  simp only [hb, rankOne] at h
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp h

#print axioms telescoping
#print axioms rankOne
#print axioms interval_renewal
end SeamChain134
