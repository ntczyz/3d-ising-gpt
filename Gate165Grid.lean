import Gate165Physical
import Gate165Network
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid165
open Gate165
abbrev Corner := Bool × Bool × Bool
abbrev Side := Bool × Bool
abbrev Cell (I J H : Type) := I × J × H
abbrev Site (I J H : Type) := Cell I J H × Corner
abbrev Block (I J H : Type) := Bool × Cell I J H
inductive Axis where | x | y | z
open Axis
variable {I J H : Type}

structure Motion (I J H : Type) where
  u : Equiv.Perm I
  v : Equiv.Perm J
  w : Equiv.Perm H

def liftBit {A : Type} (e : Equiv.Perm A) (d j : Bool) (i : A) :=
  if d && j then e i else i

def translated (e : Motion I J H) (d : Bool) (a : Corner) (r : Cell I J H) : Cell I J H :=
  (liftBit e.u d a.1 r.1,liftBit e.v d a.2.1 r.2.1,liftBit e.w d a.2.2 r.2.2)

def location (e : Motion I J H) (b : Block I J H) (a : Corner) : Site I J H :=
  (translated e b.1 a b.2,(xor b.1 a.1,xor b.1 a.2.1,xor b.1 a.2.2))

def atFace (i : Axis) (d : Bool) (s : Side) : Corner :=
  match i with
  | x => (d,s.1,s.2)
  | y => (s.1,d,s.2)
  | z => (s.1,s.2,d)

def advance (e : Motion I J H) (i : Axis) (v : Site I J H) : Site I J H :=
  let r := v.1
  let a := v.2
  match i with
  | x => ((if a.1 then e.u r.1 else r.1,r.2),!a.1,a.2)
  | y => ((r.1,if a.2.1 then e.v r.2.1 else r.2.1,r.2.2),a.1,!a.2.1,a.2.2)
  | z => ((r.1,r.2.1,if a.2.2 then e.w r.2.2 else r.2.2),a.1,a.2.1,!a.2.2)

theorem adjacent (e : Motion I J H) (i : Axis) (b : Block I J H) (s : Side) :
    advance e i (location e b (atFace i false s)) = location e b (atFace i true s) := by
  obtain ⟨d,r⟩ := b
  cases i <;> cases d <;> rfl

def unshift (e : Motion I J H) : Motion I J H := ⟨e.u.symm,e.v.symm,e.w.symm⟩
def cut (i : Axis) (a : Corner) : Bool × Side :=
  match i with
  | x => (a.1,xor a.1 a.2.1,xor a.1 a.2.2)
  | y => (a.2.1,xor a.2.1 a.1,xor a.2.1 a.2.2)
  | z => (a.2.2,xor a.2.2 a.1,xor a.2.2 a.2.1)

def owner (e : Motion I J H) (i : Axis) (v : Site I J H) : Block I J H × Side :=
  let a := cut i v.2
  ((a.1,translated (unshift e) a.1 (atFace i false a.2) v.1),a.2)

theorem lift_inv {A : Type} (p : Equiv.Perm A) (d j : Bool) (v : A) :
    liftBit p.symm d j (liftBit p d j v)=v := by simp only [liftBit]; split <;> simp

theorem lift_inv' {A : Type} (p : Equiv.Perm A) (d j : Bool) (v : A) :
    liftBit p d j (liftBit p.symm d j v)=v := by simp only [liftBit]; split <;> simp

def origins (e : Motion I J H) (i : Axis) : (Block I J H × Side) ≃ Site I J H where
  toFun a := location e a.1 (atFace i false a.2)
  invFun := owner e i
  left_inv := by
    rintro ⟨⟨d,r⟩,s⟩
    cases i <;> cases d <;>
      simp [owner,cut,location,atFace,translated,unshift,lift_inv]
  right_inv := by
    rintro ⟨r,a,b,c⟩
    cases i <;> cases a <;> cases b <;> cases c <;>
      simp [owner,cut,location,atFace,translated,unshift,lift_inv']

#print axioms adjacent
#print axioms origins
end Grid165
