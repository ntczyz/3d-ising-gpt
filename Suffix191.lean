import Grow191

/-! Interpret the suffix codes on the cubic lattice. -/
namespace Suffix191
open Stride191
def enc (a b c d e : ℕ) := a+6*(b+6*(c+6*(d+6*e)))

theorem shift (a b c d e z : ℕ)
    (ha : a<6) (hb : b<6) (hc : c<6) (hd : d<6) (he : e<6) (hz : z<6) :
    enc a b c d e < 7776 ∧
    Stride191.next (enc a b c d e) z=enc z a b c d := by
  unfold Stride191.next enc
  omega

theorem balanced (x y z : ℤ)
    (a : -6≤x ∧ x≤6) (b : -6≤y ∧ y≤6) (_c : -6≤z ∧ z≤6) :
    x+8*y+64*z=0 ↔ x=0 ∧ y=0 ∧ z=0 := by omega

theorem permitted (a b c d e z : ℕ)
    (ha : a<6) (hb : b<6) (hc : c<6) (hd : d<6) (he : e<6)
    (x : unit z+unit a≠130)
    (y : unit z+unit a+unit b+unit c≠260)
    (w : unit z+unit a+unit b+unit c+unit d+unit e≠390) :
    openStep (enc a b c d e) z=true := by
  let i := enc a b c d e
  have u0 : i%6=a := by dsimp [i,enc]; omega
  have u1 : i/6%6=b := by dsimp [i,enc]; omega
  have u2 : i/36%6=c := by dsimp [i,enc]; omega
  have u3 : i/216%6=d := by dsimp [i,enc]; omega
  have u4 : i/1296%6=e := by dsimp [i,enc]; omega
  change openStep i z=true
  simp [openStep,u0,u1,u2,u3,u4,x,y,w]

def coord (j d : ℕ) : ℤ := if d%3=j then (if d<3 then 1 else -1) else 0

theorem code (d : ℕ) (h : d<6) :
    (unit d:ℤ)=65+coord 0 d+8*coord 1 d+64*coord 2 d := by
  have e : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem small (j d : ℕ) : -1≤coord j d ∧ coord j d≤1 := by
  unfold coord
  split_ifs <;> omega

def vec (w : List ℕ) (j : ℕ) := (w.map (coord j)).sum
theorem control (w : List ℕ) (j : ℕ) : -(w.length:ℤ) ≤ vec w j ∧ vec w j ≤ w.length := by
  induction w with
  | nil => simp [vec]
  | cons d w ih =>
    have h := small j d
    simp only [vec,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    omega

theorem displacement (w : List ℕ) (hw : ∀ d ∈ w, d<6) :
    ((w.map unit).sum:ℤ)=65*w.length+vec w 0+8*vec w 1+64*vec w 2 := by
  induction w with
  | nil => simp [vec]
  | cons d w ih =>
    have g := ih (fun u h => hw u (List.mem_cons_of_mem _ h))
    have a := code d (hw d (by simp))
    simp only [vec,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    omega

theorem no_closure (w : List ℕ) (hw : ∀ d ∈ w,d<6) (short : w.length≤6)
    (move : vec w 0≠0 ∨ vec w 1≠0 ∨ vec w 2≠0) :
    (w.map unit).sum≠65*w.length := by
  intro h
  have b (j : ℕ) : -6≤vec w j ∧ vec w j≤6 := by
    have g := control w j
    omega
  have c := displacement w hw
  rw [h,Nat.cast_mul] at c
  norm_num at c
  have e := (balanced _ _ _ (b 0) (b 1) (b 2)).mp (by omega)
  omega

#print axioms shift
#print axioms balanced
#print axioms permitted
#print axioms code
#print axioms displacement
#print axioms no_closure
end Suffix191
