import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FirstPoleAlgebra

-- Direction-resolved sixth-order numerators from the independent box calculation.
def axial (q : ℚ) := q * (q ^ 4 - 2*q ^ 3 + 10*q ^ 2 + 3)
def mixed (q : ℚ) := q ^ 6 + 54*q ^ 5 + 293*q ^ 4 + 472*q ^ 3 + 293*q ^ 2 + 54*q + 1
def combined (q : ℚ) :=
  4*q ^ 6 + 161*q ^ 5 + 887*q ^ 4 + 1426*q ^ 3 + 882*q ^ 2 + 165*q + 3

theorem directionSum (q : ℚ) : axial q * (1+q) + 3 * mixed q = combined q := by
  unfold axial mixed combined
  ring

theorem clearedNormalization (q : ℚ) (h : 1 + q ≠ 0) (k : 1 - q ≠ 0) :
    (1-q^2) * (2*combined q / (3*(1-q)^5*(1+q))) =
    2*combined q / (3*(1-q)^4) := by
  field_simp
  ring

theorem valueAfterCancellation :
    2 * combined (-1) / (3 * (1-(-1:ℚ))^4) = 1 := by norm_num [combined]

-- The order-one, order-two, and order-three ordered partitions of the three edges.
theorem treeAmplitude : 1 + 6 * (-1 / 2 : ℚ) + 6 * (-1 / 2 : ℚ)^2 = -1 / 2 := by
  norm_num

theorem translationClassSum : 4 * (-1 / 2 : ℚ)^2 = 1 := by norm_num

-- For an open L by M rectangle, L,M >= 2, the normalized residue is the
-- following count of oriented three-arm stars, divided by four.
def rectStar (l m : ℚ) : ℚ :=
  (2*(l-2)*(m-1) + 2*(l-1)*(m-2)) / 4

theorem fourBoxes (l m : ℚ) :
    rectStar (l+1) (m+1) - rectStar l (m+1) - rectStar (l+1) m + rectStar l m = 1 := by
  unfold rectStar
  ring

-- Algebra after the square-lattice tree classification. The two members of
-- each double-support class have equal weight a in both directions.
theorem doubleSupportCorrection (a b : ℚ) :
    (328*a^2 + 28*b^2 + 8*(a+a)^2) -
      (344*a^2 + 28*b^2) = 16*a^2 := by ring

theorem rFiveCorrection : 16*(16/25:ℚ)^2 = 4096/625 := by norm_num

theorem finiteFieldDiagnostic :
    ((9+9)^2)%11 = 5 ∧ (2*9^2)%11 = 8 := by decide

#print axioms directionSum
#print axioms clearedNormalization
#print axioms valueAfterCancellation
#print axioms treeAmplitude
#print axioms translationClassSum
#print axioms fourBoxes
#print axioms doubleSupportCorrection
#print axioms rFiveCorrection
#print axioms finiteFieldDiagnostic
end FirstPoleAlgebra
