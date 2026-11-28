import Bands34

namespace LowBand35

abbrev Site := ℤ × Bool

def adjacent (p q : Site) : Prop :=
  (q.1 = p.1 ∧ q.2 = !p.2) ∨
  ((q.1 = p.1 + 1 ∨ q.1 = p.1 - 1) ∧ q.2 = p.2)

def moves (p : Site) : List Site :=
  [(p.1,!p.2),(p.1+1,p.2),(p.1-1,p.2)]

theorem physical (p q : Site) : q ∈ moves p ↔ adjacent p q := by
  rcases p with ⟨i,a⟩
  rcases q with ⟨j,b⟩
  simp [moves,adjacent,Prod.mk.injEq]; tauto

-- Starting point is already valid. Count simple paths on the two-row open strip.
def paths (w : ℤ) (endPt : Site) (seen : List Site) (p : Site) : ℕ → ℕ
  | 0 => if p=endPt then 1 else 0
  | n+1 => ((moves p).map (fun q =>
      if 0≤q.1 ∧ q.1<w ∧ q∉(p::seen) then paths w endPt (p::seen) q n else 0)).sum

set_option maxHeartbeats 1200000

-- Cases are separated by distances from the open ends; coordinates remain symbolic.
macro "strip_paths" : tactic => `(tactic|
  (simp [paths,moves,List.map,List.sum,Prod.mk.injEq] <;>
   split_ifs <;> omega))

theorem rail_three (w i : ℤ) (lo : 0≤i) (hi : i+1<w) :
    paths w (i+1,false) [] (i,false) 3=1 := by strip_paths

theorem rung_three (w i : ℤ) (lo : 0≤i) (hi : i<w) :
    paths w (i,true) [] (i,false) 3=
        (if 0<i then 1 else 0)+(if i+1<w then 1 else 0) := by strip_paths

theorem diagonal_two (w i : ℤ) (lo : 0≤i) (hi : i+1<w) :
    paths w (i+1,true) [] (i,false) 2=2 := by strip_paths

theorem rail_two (w i : ℤ) (lo : 0≤i) (hi : i+2<w) :
    paths w (i+2,false) [] (i,false) 2=1 := by strip_paths

theorem feedback_total (w : ℕ) (hw : 2≤w) :
    2*(3*w-2)+2*(4*(w-1))+(2*(w-2)+8*(w-1))=24*(w-1) := by omega
end LowBand35



