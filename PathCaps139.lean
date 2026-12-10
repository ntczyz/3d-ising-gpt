import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PathCaps139

def gap (x y : ℕ) : ℕ := (x-y)+(y-x)
def overlap (i j k l : ℕ) : ℕ := min j l - max i k

/-- Covariance of two products along intervals of independent bonds.
    All orders of the four endpoints, including coincidences, are covered. -/
theorem interval_minor {R : Type*} [CommRing R] (t : R) (i j k l : ℕ)
    (hij : i ≤ j) (hkl : k ≤ l) :
    t^((j-i)+(l-k)-2*overlap i j k l) - t^((j-i)+(l-k)) =
    t^(gap i k)*t^(gap j l) - t^(gap i l)*t^(gap j k) := by
  rw [← pow_add, ← pow_add]
  by_cases disjoint : j ≤ k ∨ l ≤ i
  · have zero : overlap i j k l = 0 := by unfold overlap; omega
    have eq : gap i k + gap j l = gap i l + gap j k := by unfold gap; omega
    simp [zero, eq]
  · have first : (j-i)+(l-k)-2*overlap i j k l = gap i k + gap j l := by
      unfold overlap gap
      omega
    have second : (j-i)+(l-k) = gap i l + gap j k := by unfold gap; omega
    rw [first,second]

/-- The opposite diagonal pairs of a single plaquette have nonzero
    covariance while their ordinary two-point minor is zero. -/
theorem square_obstruction (t : ℝ) (ht : 0<t) (hi : t<1) :
    let b := 2*t^2/(1+t^4)
    let a := (t+t^3)/(1+t^4)
    a*a - a*a < b - b*b := by
  dsimp
  have den : 0 < 1+t^4 := by positivity
  have one : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hi) (show 0<1+t by linarith)]
  have ident : 2*t^2/(1+t^4) - (2*t^2/(1+t^4))*(2*t^2/(1+t^4)) =
      (2*t^2*(1-t^2)^2)/(1+t^4)^2 := by
    field_simp [den.ne']
    ring
  rw [sub_self,ident]
  positivity

/-- The vanishing radicand of the uniform-temperature planar sector. -/
theorem diagonal_radicand (t : ℝ) :
    (1+t^2-(1-t^2)*t)^2-4*t^2 =
    (1-t^2)*(1-2*t-t^2)*(1+t^2) := by ring

/-- Eliminate the two square roots that arise in the sine integral. -/
theorem cap_biquadratic (x y a d v S : ℝ) (hd : d ≠ 0)
    (hsum : x^2+y^2=2*v) (hdiff : x^2-y^2=4*a*d)
    (hcap : x-y=2*d*S) : d^2*S^4-v*S^2+a^2=0 := by
  have h : (x-y)^4-2*(x^2+y^2)*(x-y)^2+(x^2-y^2)^2=0 := by ring
  rw [hsum,hdiff,hcap] at h
  have zero : (16*d^2)*(d^2*S^4-v*S^2+a^2)=0 := by linear_combination h
  exact (mul_eq_zero.mp zero).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hd))

#print axioms interval_minor
#print axioms square_obstruction
#print axioms diagonal_radicand
#print axioms cap_biquadratic
end PathCaps139
