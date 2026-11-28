import Mathlib.Tactic.Linarith
namespace Paths32
abbrev P := ℤ × ℤ × ℤ
def north (l j : ℤ) : P :=
  if j=0 then (0,-l,0) else if j=2*l+2 then (0,l,0) else (0,j-1-l,1)
def east (l j : ℤ) : P :=
  if j=0 then (-l,0,0) else if j=1 then (-l,0,1)
  else if j=2*l+3 then (l,0,1) else if j=2*l+4 then (l,0,0)
  else (j-2-l,0,2)
def adj (p q : P) := (q.1=p.1+1 ∧ q.2=p.2) ∨
  (q.2.1=p.2.1+1 ∧ q.1=p.1 ∧ q.2.2=p.2.2) ∨
  (q.1=p.1 ∧ q.2.1=p.2.1 ∧ (q.2.2=p.2.2+1 ∨ q.2.2=p.2.2-1))
theorem north_steps (l j : ℤ) (_hl : 1≤l) (hj : 0≤j) (hu : j<2*l+2) :
    adj (north l j) (north l (j+1)) := by
  unfold north
  split_ifs <;> simp [adj]  <;> omega
theorem east_steps (l j : ℤ) (hl : 1≤l) (hj : 0≤j) (hu : j<2*l+4) :
    adj (east l j) (east l (j+1)) := by
  unfold east
  split_ifs <;> simp [adj]  <;> omega
theorem disjoint_paths (l i j : ℤ) (hl : 1≤l) : north l i ≠ east l j := by
  intro h
  unfold north east at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
theorem simple_north (l i j : ℤ) (hl : 1≤l) (h : north l i=north l j) : i=j := by
  unfold north at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at * <;> omega
theorem simple_east (l i j : ℤ) (hl : 1≤l) (h : east l i=east l j) : i=j := by
  unfold east at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at * <;> omega
end Paths32




