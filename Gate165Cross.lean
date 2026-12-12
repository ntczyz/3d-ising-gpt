import Gate165Sign
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Gate165
variable {I : Type} [Fintype I] [LinearOrder I]
variable {a b : I}

def term (f g : Tensor I) (x y : State I) (i : I) :=
  if x i=y i then 0 else phase i x y * f (turn i x) * g (turn i y)

def matchgate (f : Tensor I) := ∀ x y,∑ i,term f f x y i=0

def change (a b : I) (c : Bool) (f : Tensor I) (x : State I) :=
  mark a b c x * f (jump a b x)

def gate (a b : I) (c : Bool) (t : ℝ) (f : Tensor I) (x : State I) :=
  f x + t * change a b c f x

def residue (a b : I) (c : Bool) (f : Tensor I) (x y : State I) (i : I) :=
  term (change a b c f) f x y i + term f (change a b c f) x y i -
  (mark a b c x * term f f (jump a b x) y i + mark a b c y * term f f x (jump a b y) i)

theorem rel_eq (x y : Bool) : spin x * spin y=rel x y := by
  cases x <;> cases y <;> norm_num [spin,rel]

theorem phase_shift (h : a<b) (c : Bool) (x y : State I) :
    phase b x y = phase a x y * rel (x (if c then b else a)) (y (if c then b else a)) *
      mark a b c x * mark a b c y := by
  rw [phase,phase,transport h c x,transport h c y,←rel_eq]
  ring

theorem offsite (h : a<b) (c : Bool) (f : Tensor I) (x y : State I) (i : I)
    (u : i≠a) (v : i≠b) : residue a b c f x y i=0 := by
  have s (z : State I) : jump a b z i=z i := by simp [jump,turn,u,v]
  simp only [residue,term,s,change,pass,phase,pre_jump,mark,sign_turn]
  by_cases e : x i=y i
  · simp [e]
  rw [if_neg e,if_neg e,if_neg e,if_neg e]
  rcases lt_or_gt_of_ne u with l|l
  · have k : i ∉ arc a b c := by
      cases c <;> simp [arc,line,mid,l.not_le,not_lt.mpr l.le]
    simp only [if_neg k,if_neg (not_lt.mpr l.le),if_neg (not_lt.mpr (l.trans h).le)]
    ring
  rcases lt_or_gt_of_ne v with r|r
  · have k : i ∈ arc a b c := by cases c <;> simp [arc,line,mid,l,r,l.le,r.le]
    simp only [if_pos k,if_pos l,if_neg (not_lt.mpr r.le)]
    ring
  · have k : i ∉ arc a b c := by
      cases c <;> simp [arc,line,mid,r.not_le,not_lt.mpr r.le]
    simp only [if_neg k,if_pos l,if_pos r]
    ring

theorem double (a b : I) (c : Bool) (f : Tensor I) (x y : State I) (i : I) :
    term (change a b c f) (change a b c f) x y i =
      (mark a b c x * mark a b c y) * term f f (jump a b x) (jump a b y) i := by
  have q : jump a b x i=jump a b y i ↔ x i=y i := by
    simp only [jump,turn];split_ifs <;> cases x i <;> cases y i <;> decide
  simp only [term,q,change,pass,phase,pre_jump,mark,sign_turn]
  by_cases e : x i=y i
  · simp [e]
  simp only [if_neg e]
  split_ifs <;> ring

#print axioms offsite
#print axioms double
end Gate165
