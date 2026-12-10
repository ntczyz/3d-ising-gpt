import PairMonodromy136
import Mathlib.Tactic.Linarith

namespace MatchingFace138
open PowerSeries
open scoped BigOperators
noncomputable section

/-- Saturating the boundary requirements leaves no horizontal edge inside. -/
theorem sharp (left right inside first last : ℕ)
    (hl : first≤2*left) (hr : last≤2*right)
    (h : 2*(left+right+inside)=first+last) :
    inside=0 ∧ first=2*left ∧ last=2*right := by omega

/-- Taking the minimal additive grade commutes with the logarithmic derivative.
    Here the inner series indexes the nonnegative slack 2h−first−last. -/
theorem take_face {R : Type*} [CommRing R]
    (Z L : PowerSeries (PowerSeries R))
    (h : Z*derivative (PowerSeries R) L=derivative (PowerSeries R) Z) :
    PowerSeries.map (constantCoeff R) Z *
      derivative R (PowerSeries.map (constantCoeff R) L)=
      derivative R (PowerSeries.map (constantCoeff R) Z) := by
  have out := congrArg (PowerSeries.map (constantCoeff R)) h
  simpa only [map_mul,PairMonodromy136.map_deriv] using out

/-- With zero horizontal edges inside, the even condition at a single site
    forces its two successive vertical occupation bits to agree. -/
theorem straight (u v : Bool) (even : Even (u.toNat+v.toNat)) : u=v := by
  cases u <;> cases v <;> simp_all

#print axioms sharp
#print axioms take_face
#print axioms straight
end
end MatchingFace138
