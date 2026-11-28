import Sparse57
import Mathlib.Tactic.Linarith

namespace Walk98
open Sparse57 (Point dirs shift)

def dist (a b : Point) : ℤ :=
  |a.1-b.1| + |a.2.1-b.2.1| + |a.2.2-b.2.2|

theorem dist_self (a : Point) : dist a a=0 := by simp [dist]

theorem dist_comm (a b : Point) : dist a b=dist b a := by
  unfold dist
  rw [abs_sub_comm a.1 b.1, abs_sub_comm a.2.1 b.2.1, abs_sub_comm a.2.2 b.2.2]

theorem triangle (a b c : Point) : dist a c ≤ dist a b + dist b c := by
  unfold dist
  linarith [abs_sub_le a.1 b.1 c.1, abs_sub_le a.2.1 b.2.1 c.2.1,
    abs_sub_le a.2.2 b.2.2 c.2.2]

theorem real_edge (a d : Point) (hd : d ∈ dirs) : dist a (shift a d)=1 := by
  simp [Sparse57.dirs] at hd
  rcases hd with h|h|h|h|h|h <;> rw [h] <;> simp [dist,Sparse57.shift]

def endpoint : Point → List Point → Point
  | a, [] => a
  | a, d::ds => endpoint (shift a d) ds

def valid (ds : List Point) : Prop := ∀ d ∈ ds, d ∈ dirs

theorem endpoint_append (a : Point) (p q : List Point) :
    endpoint a (p++q) = endpoint (endpoint a p) q := by
  induction p generalizing a with
  | nil => rfl
  | cons d _ ih => exact ih (shift a d)

theorem distance_le_length (a : Point) (ds : List Point) (h : valid ds) :
    dist a (endpoint a ds) ≤ (ds.length:ℤ) := by
  induction ds generalizing a with
  | nil => simp [endpoint,dist_self]
  | cons d ds ih =>
    have good : d ∈ dirs := h d (by simp)
    have tail : valid ds := fun e he => h e (by simp [he])
    have rest := ih (shift a d) tail
    have tri := triangle a (shift a d) (endpoint (shift a d) ds)
    rw [real_edge a d good] at tri
    simp only [endpoint,List.length_cons,Nat.cast_succ]
    linarith

-- The split is at any occurrence of an outside vertex; edges may repeat.
theorem detour (a b v : Point) (p q : List Point) (R : ℕ)
    (hp : valid p) (hq : valid q) (hv : endpoint a p=v)
    (hb : endpoint v q=b) (outside : (R:ℤ)<dist a v) :
    2*((R:ℤ)+1)-dist a b ≤ ((p++q).length:ℤ) := by
  have u := distance_le_length a p hp
  have w := distance_le_length v q hq
  rw [hv] at u
  rw [hb] at w
  have t := triangle a b v
  rw [dist_comm b v] at t
  simp only [List.length_append,Nat.cast_add]
  omega

end Walk98
