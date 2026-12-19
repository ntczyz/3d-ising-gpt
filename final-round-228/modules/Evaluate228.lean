import Half228
import Finite228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

def fromZ (y:ℝ) := eval₂RingHom (Int.castRingHom ℝ) y

theorem fromZX (y:ℝ) : fromZ y X=y := eval₂_X (Int.castRingHom ℝ) y
theorem fromZC (y:ℝ) (a:ℤ) : fromZ y (C a)=a := eval₂_C (Int.castRingHom ℝ) y

variable (L:ℕ) [NeZero L]
theorem evalPiece (q:ℝ) (k:ℕ) (S:Finset (Tor L)) :
    ↑(fromZ (q^2) (if k=S.card then X^(edges L S/2) else 0))=(torTerm L q S).coeff k := by
  rw [torTerm,coeff_C_mul_X_pow]
  by_cases h:k=S.card
  · rw [if_pos h,if_pos h,map_pow,fromZX,←pow_mul,(cutHalf L S).1,Complex.ofReal_pow]
  · rw [if_neg h,if_neg h,map_zero,Complex.ofReal_zero]

theorem evalZQ (q:ℝ) (k:ℕ) : ↑(fromZ (q^2) (zQ L k))=(torPoly L q).coeff k := by
  have h : torPoly L q=∑S:Finset (Tor L),torTerm L q S := rfl
  rw [h,finset_sum_coeff,zQ,pieces,map_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro S _
  simp only [true_and]
  exact evalPiece L q k S

theorem evalZH (q:ℝ) (k:ℕ) : ↑(fromZ (q^2) (zH L k))=(torPin L q 0).coeff k := by
  rw [torPin,finset_sum_coeff,zH,pieces,map_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro S _
  by_cases h : 0∈S
  · simp only [h,true_and,if_true]
    exact evalPiece L q k S
  · simp [h]

theorem zStepExact (q:ℝ) (m k:ℕ) :
    ↑(fromZ (q^2) (zStep L m k))=stepQ (torPoly L q) (torPin L q 0) m k := by
  induction m generalizing k with
  | zero => simp only [zStep,stepQ,evalZH]
  | succ m ih =>
    simp only [zStep,stepQ,map_sub,map_mul,Complex.ofReal_sub,Complex.ofReal_mul,ih,evalZQ]

#print axioms evalZQ
#print axioms evalZH
#print axioms zStepExact

end Audit228
end
