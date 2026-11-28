import Mathlib.Tactic.Ring

namespace Axial98

-- Four incident transverse edge indicators at a fixed axial vertex,
-- for a configuration fixed by the half-turn.
theorem transverse_even (y z : Nat) :
    (y+z+y+z)%2=0 := by omega

-- In an orbit of the quarter-turn which is not half-turn invariant
-- all four elements are distinct.
theorem orbit_four {S : Type*} (r : S → S) (a : S)
    (period : ∀ s, r (r (r (r s))) = s) (moving : r (r a) ≠ a) :
    a ≠ r a ∧ a ≠ r (r a) ∧ a ≠ r (r (r a)) ∧
    r a ≠ r (r a) ∧ r a ≠ r (r (r a)) ∧ r (r a) ≠ r (r (r a)) := by
  have inj : Function.Injective r := by
    intro s t h
    simpa only [period] using congrArg (fun x => r (r (r x))) h
  have h1 : a ≠ r a := by
    intro h
    exact moving ((congrArg r h).symm.trans h.symm)
  have h3 : a ≠ r (r (r a)) := by
    intro h
    exact h1 (((congrArg r h).trans (period a)).symm)
  exact ⟨h1, Ne.symm moving, h3, fun h => h1 (inj h),
    fun h => moving (inj h).symm, fun h => h1 (inj (inj h))⟩

-- H is the common contribution off the axis from half-turn-fixed sets.
theorem difference_factor {R : Type*} [CommRing R] (line H N D : R) :
    (line*H+4*N)-line*(H+4*D)=4*(N-line*D) := by ring

-- Actual two-layer cross: vertices 0..4 below and 5..9 above.
-- The two centers are 0 and 5. Edges carry their physical unit weights.
def crossEdges : List (Nat × Nat) :=
  (List.range 5).map (fun j => (j,j+5)) ++
  (List.range 4).map (fun j => (0,j+1)) ++
  (List.range 4).map (fun j => (5,j+6))

def enumerate : Array Nat × Array Nat := Id.run do
  let mut even := Array.mkArray 14 0
  let mut odd := Array.mkArray 14 0
  for s in List.range (2^13) do
    let mut source := 0
    let mut size := 0
    for (j,e) in crossEdges.enum do
      if s.testBit j then
        source := source ^^^ (2^e.1 + 2^e.2)
        size := size+1
    if source == 0 then even := even.modify size (·+1)
    if source == 33 then odd := odd.modify size (·+1)
  return (even,odd)

theorem physical_two_crosses :
    enumerate = (#[1,0,0,0,4,0,6,0,0,0,4,0,1,0],
                 #[0,1,0,4,0,0,0,6,0,4,0,0,0,1]) := by native_decide

end Axial98
