import Orbit149

/-! The central vertex is black. The three leaves are white.
    Each of the seven gates fixes a state whenever its trigger is off.
    The rank table has no assumed meaning. Its descent is checked below. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Orbit149.Star
abbrev State := Bits × Bits × Bits × Bits
def label (x : State) : Bits :=
  sum (sum (code true x.1) (code false x.2.1))
      (sum (code false x.2.2.1) (code false x.2.2.2))
def silent (x : State) : Option Bool :=
  joining (joining (joining (joining (some x.1.2) x.1) x.2.1) x.2.2.1) x.2.2.2
def flipS (d : Bits) : Bits := (!d.1,d.2)
def site (d : Bits) : Bits := (d.1,xor d.1 d.2)
def cross (d a : Bits) : Bits := if d.2=a.2 then d else flipS d
def game (x : State) (j : Fin 7) : State :=
  let (a,b,c,d) := x
  match j.val with
  | 0 => (site a,b,c,d)
  | 1 => (a,site b,c,d)
  | 2 => (a,b,site c,d)
  | 3 => (a,b,c,site d)
  | 4 => (cross a b,cross b a,c,d)
  | 5 => (cross a c,b,cross c a,d)
  | _ => (cross a d,b,c,cross d a)
def net : Net State := ⟨label,silent,fun x y => ∃ j, game x j=y⟩
def port (i : Fin 4) : Port State :=
  match i.val with
  | 0 => ⟨true,fun x => x.1.2,fun (a,b,c,d) => (flipS a,b,c,d)⟩
  | 1 => ⟨false,fun x => x.2.1.2,fun (a,b,c,d) => (a,flipS b,c,d)⟩
  | 2 => ⟨false,fun x => x.2.2.1.2,fun (a,b,c,d) => (a,b,flipS c,d)⟩
  | _ => ⟨false,fun x => x.2.2.2.2,fun (a,b,c,d) => (a,b,c,flipS d)⟩

theorem stable : ∀ (x : State) (j : Fin 7), label x=label (game x j) ∧
    silent x=silent (game x j) ∧ game (game x j) j=x := by decide

theorem valid : Valid net := by
  constructor
  · rintro x y ⟨j,rfl⟩
    exact (stable x j).1
  · rintro x y ⟨j,rfl⟩
    exact (stable x j).2.1

theorem fits (i : Fin 4) : Fits net (port i) := by
  constructor
  · revert i; decide
  · revert i; decide
  · revert i; decide
  · revert i; decide

def ranks : Array Nat :=
-- ranks begin
  #[0,0,2,1,0,0,2,1,2,2,4,3,1,1,3,2,
    16,4,2,3,0,4,2,3,6,2,4,3,1,5,3,4,
    6,14,4,13,6,2,12,3,4,8,10,9,7,3,11,4,
    15,5,3,4,1,5,3,4,7,3,5,4,2,6,4,5,
    16,4,2,3,8,4,2,3,6,6,4,5,7,5,3,4,
    8,4,4,3,8,4,4,3,6,6,4,5,7,5,5,4,
    6,6,12,5,6,10,4,11,8,8,10,9,7,9,5,10,
    7,5,5,4,9,5,5,4,7,7,5,6,8,6,6,5,
    6,14,12,13,6,10,12,11,8,8,10,9,7,9,11,10,
    6,10,12,11,6,10,12,11,8,8,10,9,7,9,11,10,
    8,8,10,9,12,8,10,9,10,10,0,11,11,9,11,10,
    7,9,13,10,7,11,11,12,9,9,11,10,8,10,12,11,
    15,5,3,4,9,5,3,4,7,7,5,6,8,6,4,5,
    9,5,5,4,9,5,5,4,7,7,5,6,8,6,6,5,
    7,7,13,6,7,11,5,12,9,9,11,10,8,10,6,11,
    8,6,6,5,10,6,6,5,8,8,6,7,9,7,7,6]
-- ranks end
def idx (a : Bits) : Nat := a.1.toNat + 2*a.2.toNat
def depth (x : State) : Nat :=
  let (a,b,c,d) := x
  ranks[idx a + 4*(idx b + 4*(idx c + 4*idx d))]!
def point (g : Bits) : State :=
  let u := (true,false)
  let z := (false,false)
  match g with
  | (false,false) => (z,u,u,z)
  | (false,true) => (u,u,z,z)
  | (true,false) => (z,u,z,z)
  | (true,true) => (u,z,z,z)

theorem descent : ∀ x : State, silent x = none →
    x = point (label x) ∨ ∃ j, depth (game x j) < depth x := by decide

theorem reduce (x : State) (live : silent x=none) :
    Can net x (point (label x)) := by
  rcases descent x live with eq | ⟨j,_less⟩
  · exact congrArg (Can net x) eq ▸ Can.refl x
  · have l := (stable x j).2.1.symm.trans live
    have k := reduce (game x j) l
    rw [← (stable x j).1] at k
    exact .trans (.step (show net.edge x (game x j) from ⟨j,rfl⟩)) k
termination_by depth x
decreasing_by exact _less

theorem full : Full net := by
  intro x y a b h
  have k := reduce x a
  change label x=label y at h
  rw [h] at k
  exact k.trans (reduce y b).symm
#print axioms valid
#print axioms fits
#print axioms full
end Orbit149.Star
