import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Profile139

-- Lost, gained and retained vertices split two successive occupation sets.
-- A minimal increasing step cannot lose an occupied vertex; every used edge
-- must spend both endpoints on the entering set.
theorem nested_rise (lost gained retained old newSize h : Nat)
    (hold : lost+retained = 2*old) (hnew : gained+retained = 2*newSize)
    (hup : old ≤ newSize) (hsource : lost+gained ≤ 2*h)
    (hmin : h = newSize-old) :
    lost = 0 ∧ gained = 2*h := by omega

theorem nested_fall (lost gained retained old newSize h : Nat)
    (hold : lost+retained = 2*old) (hnew : gained+retained = 2*newSize)
    (hdown : newSize ≤ old) (hsource : lost+gained ≤ 2*h)
    (hmin : h = old-newSize) :
    gained = 0 ∧ lost = 2*h := by omega

variable {R : Type*} [CommRing R]

-- Count labelled opening choices, requiring at least one in the last bin.
-- u is the weight of openings at earlier layers, w that of the last bin.
def hasLast (u w : R) : Nat → R
  | 0 => 0
  | n+1 => (u+w)*hasLast u w n + w*u^n

theorem earliest_peak (u w r : R) (b : Nat) :
    hasLast u w b * r^b = ((u+w)*r)^b - (u*r)^b := by
  have h : hasLast u w b = (u+w)^b-u^b := by
    induction b with
    | zero => simp [hasLast]
    | succ n ih => simp only [hasLast, ih, pow_succ]; ring
  rw [h, mul_pow, mul_pow]
  ring

-- Uniform seam weight x=w². Infinite left and right depth sums are
-- x/(1-x) and 1/(1-x); excluding openings at the newest layer subtracts x.
theorem interior_arguments {K : Type*} [Field K] (t x : K) (hx : 1-x ≠ 0) :
    t^2*(x/(1-x))*(1/(1-x))=t^2*x/(1-x)^2 ∧
    t^2*(x/(1-x)-x)*(1/(1-x))=t^2*x^2/(1-x)^2 := by
  constructor
  all_goals field_simp [hx]
  all_goals ring_nf
  all_goals simp

-- The one-replica coefficient of a central two-vertex valley.
theorem valley_replica (q u e : R) :
    q*(u+(q-1)*e)^2 = q*(u-e)^2 + q^2*(2*(u-e)*e+q*e^2) := by ring

abbrev Pt := Int × Int
def directions : List Pt := [(1,0),(-1,0),(0,1),(0,-1)]
def step (a b : Pt) : Pt := (a.1+b.1,a.2+b.2)
def farEnds : List Pt := Id.run do
  let mut ends := []
  for x in directions do
    for b in directions do
      let y := step x b
      if y != (0,0) then
        for c in directions do
          let z := step y c
          if z != x && z != (0,0) then ends := z :: ends
  return ends

def rootedValley : Int :=
  let paths := farEnds
  paths.eraseDups.foldl (fun n z => n +
    ((paths.count z : Int) - (if directions.contains z then 7 else 0))^2) 0

theorem square_valley : rootedValley = 2*88 := by decide

#print axioms nested_rise
#print axioms earliest_peak
#print axioms interior_arguments
#print axioms square_valley
end Profile139
