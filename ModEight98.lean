import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ModEight98
variable {R : Type*} [CommRing R]

-- All congruences are ordinary divisibility in R. This applies unchanged
-- to integral formal series and to truncated series rings.
theorem denominator_reduction (D₃ H D₂ C₃ C₂ L V : R)
    (hunit : V*D₃=1)
    (hnum : (8:R) ∣ D₃*(C₃-L)-2*H*D₂*(C₂-L))
    (hden : (2:R) ∣ D₃-H*D₂)
    (heven : (2:R) ∣ C₂-L) :
    (8:R) ∣ C₃-L-2*(C₂-L) := by
  obtain ⟨a,ha⟩ := hnum
  obtain ⟨b,hb⟩ := hden
  obtain ⟨c,hc⟩ := heven
  have cross : D₃*(C₃-L-2*(C₂-L))=8*(a-b*c) := by
    linear_combination ha - 2*(C₂-L)*hb - 4*b*hc
  refine ⟨V*(a-b*c),?_⟩
  calc
    C₃-L-2*(C₂-L) = (V*D₃)*(C₃-L-2*(C₂-L)) := by rw [hunit,one_mul]
    _ = V*(8*(a-b*c)) := by rw [mul_assoc,cross]
    _ = 8*(V*(a-b*c)) := by ring

-- Elements 0..7 encode r^i s^j as i+4j.
def elements := List.range 8
def times (a b : Nat) :=
  ((a%4 + (if a<4 then b%4 else 4-b%4))%4) + 4*((a/4+b/4)%2)

def orbitCheck (mask : Nat) : Bool := Id.run do
  let H := elements.filter (fun x => mask.testBit x)
  if !mask.testBit 0 || mask.testBit 2 then return true
  if !(H.all (fun x => H.all (fun y => mask.testBit (times x y)))) then return true
  let coset := fun x => H.foldl (fun m y => min m (times x y)) 8
  let reps := (elements.map coset).eraseDups
  let nfix := fun h => (reps.filter (fun x => coset (times h x)==x)).length
  return (reps.length % 8 == (2*(nfix 4+nfix 5)) % 8)

-- All transitive D4-orbits D4/H having no r^2-fixed point.
theorem dihedral_orbits : (List.range 256).all orbitCheck=true := by native_decide

end ModEight98
