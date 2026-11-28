import Mathlib.Tactic.Ring

namespace ScrewMatching
abbrev P := ℤ × ℤ
def rot (p : P) : P := (-p.2,p.1)
def turn (z : ℤ) (p : P) : P :=
  if z%4=0 then p else if z%4=1 then rot p else if z%4=2 then rot (rot p)
  else rot (rot (rot p))
def flip (i : ℤ) := if i%2=0 then i+1 else i-1
def box (i : ℤ) : Prop := i=0 ∨ i=1
instance (i : ℤ) : Decidable (box i) := inferInstanceAs (Decidable (i=0 ∨ i=1))
def base (p : P) : P :=
  if box p.1 ∧ box p.2 then (p.1,flip p.2) else (flip p.1,p.2)
theorem flip_twice (i : ℤ) : flip (flip i)=i := by
  by_cases hi : i%2=0 <;> simp (disch := omega) only [flip,if_pos,if_neg] <;> omega
theorem box_flip (i : ℤ) : box (flip i) ↔ box i := by unfold box flip; split <;> omega
theorem base_twice (p : P) : base (base p)=p := by
  rcases p with ⟨x,y⟩
  by_cases h : box x ∧ box y <;> simp [base,h,box_flip,flip_twice]
theorem base_adj (p : P) : (base p).1=p.1 ∧ ((base p).2=p.2+1 ∨ (base p).2=p.2-1) ∨
    (base p).2=p.2 ∧ ((base p).1=p.1+1 ∨ (base p).1=p.1-1) := by
  rcases p with ⟨x,y⟩
  simp only [base,flip]; split <;> simp <;> split <;> omega

theorem turn_inv (z : ℤ) (p : P) : turn (-z) (turn z p)=p := by
  rcases p with ⟨x,y⟩
  have : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega
  rcases this with h|h|h|h <;> simp (disch := omega) only [turn,if_pos,if_neg,rot,neg_neg]
theorem turn_next (z : ℤ) (p : P) : turn (z+1) p=rot (turn z p) := by
  rcases p with ⟨x,y⟩
  have : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega
  rcases this with h|h|h|h <;> simp (disch := omega) only [turn,if_pos,if_neg,rot,neg_neg]
def mate (z : ℤ) (p : P) := turn z (base (turn (-z) p))
def adj (p q : P) := (q.1=p.1 ∧ (q.2=p.2+1 ∨ q.2=p.2-1)) ∨
    (q.2=p.2 ∧ (q.1=p.1+1 ∨ q.1=p.1-1))
theorem rot_adj (p q : P) (h : adj p q) : adj (rot p) (rot q) := by
  unfold adj rot at *; simp only at *; omega
theorem turn_adj (z : ℤ) (p q : P) (h : adj p q) : adj (turn z p) (turn z q) := by
  unfold turn
  split <;> (try split) <;> (try split) <;> repeat first | assumption | apply rot_adj
theorem mate_adj (z : ℤ) (p : P) : adj p (mate z p) := by
  have h := turn_adj z _ _ (base_adj (turn (-z) p))
  have hh : turn z (turn (-z) p)=p := by simpa using turn_inv (-z) p
  simpa only [hh,mate] using h
theorem mate_twice (z : ℤ) (p : P) : mate z (mate z p)=p := by
  simp only [mate,turn_inv,base_twice]
  simpa using turn_inv (-z) p
theorem screw (z : ℤ) (p : P) : mate (z+1) (rot p)=rot (mate z p) := by
  have h : rot p= turn (z+1) (turn (-z) p) := by
    rw [turn_next]; congr 1; simpa using (turn_inv (-z) p).symm
  unfold mate
  rw [h,turn_inv,turn_next]

-- Twice the center of the unique exceptional square in the layer.
-- A translation preserving the matching must translate these centers.
theorem centre_stabilizer (a b h : ℤ)
    (move : ∀ z : ℤ, turn (z+h) (1,1) =
      ((turn z (1,1)).1+2*a,(turn z (1,1)).2+2*b)) :
    a=0 ∧ b=0 ∧ h%4=0 := by
  have h0 := move 0
  have h2 := move 2
  have : h%4=0 ∨ h%4=1 ∨ h%4=2 ∨ h%4=3 := by omega
  rcases this with hr|hr|hr|hr <;>
    norm_num [turn,rot] at h0 h2 <;>
    simp (disch := omega) only [if_pos,if_neg,Prod.mk.injEq] at h0 h2 <;> omega
end ScrewMatching
