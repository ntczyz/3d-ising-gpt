import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List

namespace ThreeRow104

-- Gap products may be independent. A shared position corresponds to gap 1.
def kernel {R : Type*} [CommRing R] (a b c d e : R) : Nat → Nat → R
  | 0,1 | 1,0 => a
  | 0,2 | 2,0 => a*b
  | 0,3 | 3,0 => a*b*c
  | 0,4 | 4,0 => a*b*c*d
  | 0,5 | 5,0 => a*b*c*d*e
  | 1,2 | 2,1 => b
  | 1,3 | 3,1 => b*c
  | 1,4 | 4,1 => b*c*d
  | 1,5 | 5,1 => b*c*d*e
  | 2,3 | 3,2 => c
  | 2,4 | 4,2 => c*d
  | 2,5 | 5,2 => c*d*e
  | 3,4 | 4,3 => d
  | 3,5 | 5,3 => d*e
  | 4,5 | 5,4 => e
  | _,_ => 1

set_option maxHeartbeats 6000000

def defect {R : Type*} [CommRing R] (g : Nat → Nat → R)
    (a b c p q r : Nat) : R :=
  let projected := fun i => g q r*g i p - g p r*g i q + g p q*g i r
  let det := g a p*(g b q*g c r-g b r*g c q) -
    g a q*(g b p*g c r-g b r*g c p) + g a r*(g b p*g c q-g b q*g c p)
  g b c*projected a-g a c*projected b+g a b*projected c+det

theorem sorted_six {R : Type*} [CommRing R] (a b c d e : R) :
    let witness := fun i j k l m n => defect (kernel a b c d e) i j k l m n = a*c*e
    witness 0 1 2 3 4 5 ∧
    witness 0 1 3 2 4 5 ∧
    witness 0 1 4 2 3 5 ∧
    witness 0 1 5 2 3 4 ∧
    witness 0 2 3 1 4 5 ∧
    witness 0 2 4 1 3 5 ∧
    witness 0 2 5 1 3 4 ∧
    witness 0 3 4 1 2 5 ∧
    witness 0 3 5 1 2 4 ∧
    witness 0 4 5 1 2 3 ∧
    witness 1 2 3 0 4 5 ∧
    witness 1 2 4 0 3 5 ∧
    witness 1 2 5 0 3 4 ∧
    witness 1 3 4 0 2 5 ∧
    witness 1 3 5 0 2 4 ∧
    witness 1 4 5 0 2 3 ∧
    witness 2 3 4 0 1 5 ∧
    witness 2 3 5 0 1 4 ∧
    witness 2 4 5 0 1 3 ∧
    witness 3 4 5 0 1 2 := by
  dsimp [defect,kernel]
  repeat' apply And.intro
  all_goals ring

def det3 {R : Type*} [CommRing R] (g : Nat → Nat → R) (a b c p q r : Nat) :=
  g a p*(g b q*g c r-g b r*g c q) - g a q*(g b p*g c r-g b r*g c p)
    + g a r*(g b p*g c q-g b q*g c p)

-- A triple survives only when consecutive paired intervals are separated.
theorem sorted_det {R : Type*} [CommRing R] (a b c d e : R) :
    let g := kernel a b c d e
    det3 g 0 1 2 3 4 5 = 0 ∧
    det3 g 0 1 3 2 4 5 = 0 ∧
    det3 g 0 1 4 2 3 5 = 0 ∧
    det3 g 0 1 5 2 3 4 = 0 ∧
    det3 g 0 2 3 1 4 5 = 0 ∧
    det3 g 0 2 4 1 3 5 = g 0 1*g 2 3*g 4 5*(1-(g 1 2)^2)*(1-(g 3 4)^2) ∧
    det3 g 0 2 5 1 3 4 = g 0 1*g 2 3*g 5 4*(1-(g 1 2)^2)*(1-(g 3 4)^2) ∧
    det3 g 0 3 4 1 2 5 = g 0 1*g 3 2*g 4 5*(1-(g 1 2)^2)*(1-(g 3 4)^2) ∧
    det3 g 0 3 5 1 2 4 = g 0 1*g 3 2*g 5 4*(1-(g 1 2)^2)*(1-(g 3 4)^2) ∧
    det3 g 0 4 5 1 2 3 = 0 ∧
    det3 g 1 2 3 0 4 5 = 0 ∧
    det3 g 1 2 4 0 3 5 = g 1 0*g 2 3*g 4 5*(1-(g 1 2)^2)*(1-(g 3 4)^2) ∧
    det3 g 1 2 5 0 3 4 = g 1 0*g 2 3*g 5 4*(1-(g 1 2)^2)*(1-(g 3 4)^2) ∧
    det3 g 1 3 4 0 2 5 = g 1 0*g 3 2*g 4 5*(1-(g 1 2)^2)*(1-(g 3 4)^2) ∧
    det3 g 1 3 5 0 2 4 = g 1 0*g 3 2*g 5 4*(1-(g 1 2)^2)*(1-(g 3 4)^2) ∧
    det3 g 1 4 5 0 2 3 = 0 ∧
    det3 g 2 3 4 0 1 5 = 0 ∧
    det3 g 2 3 5 0 1 4 = 0 ∧
    det3 g 2 4 5 0 1 3 = 0 ∧
    det3 g 3 4 5 0 1 2 = 0 := by
  dsimp [det3,kernel]
  repeat' apply And.intro
  all_goals ring

end ThreeRow104
