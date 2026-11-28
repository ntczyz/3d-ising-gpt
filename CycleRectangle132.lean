import CycleLattice132
namespace CycleRectangle132
open Sparse57 (Point)
open Incident102 (Edge tip)
open CycleTrace132 CycleLattice132 CutCount131
noncomputable section

-- The induced perimeter of the rectangle [0,k] × [0,2] in the z=0 plane.
-- Half-open sides assign each corner to exactly one directed walk step.
def site (k i : ℤ) : Point :=
  if i<k then (i,0,0) else if i<k+2 then (k,i-k,0)
  else if i<2*k+2 then (2*k+2-i,2,0) else (0,2*k+4-i,0)
def bond (k i : ℤ) : Edge :=
  if i<k then ((i,0,0),0) else if i<k+2 then ((k,i-k,0),1)
  else if i<2*k+2 then ((2*k+1-i,2,0),0) else ((0,2*k+3-i,0),1)
def advance (k i : ℤ) := if i=2*k+3 then 0 else i+1

theorem distinct (k i j : ℤ) (hk : 2≤k) (_il : 0≤i) (iu : i<2*k+4) (_jl : 0≤j) (ju : j<2*k+4) :
    (site k i=site k j → i=j) ∧ (bond k i=bond k j → i=j) := by
  constructor
  · intro h
    unfold site at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  · intro h
    unfold bond at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem endpoints (k i : ℤ) (hk : 2≤k) (il : 0≤i) (iu : i<2*k+4) :
    ((bond k i).1=site k i ∧ tip (bond k i)=site k (advance k i)) ∨
    ((bond k i).1=site k (advance k i) ∧ tip (bond k i)=site k i) := by
  unfold advance
  split_ifs <;> unfold bond site <;> split_ifs <;> norm_num [tip] <;> omega

theorem chords (k i j : ℤ) (d : Fin 3) (hk : 2≤k)
    (_il : 0≤i) (iu : i<2*k+4) (_jl : 0≤j) (_ju : j<2*k+4)
    (eqn : tip (site k i,d)=site k j) : bond k i=(site k i,d) ∨ bond k j=(site k i,d) := by
  have cases3 : d=0 ∨ d=1 ∨ d=2 := by fin_cases d <;> decide
  rcases cases3 with rfl|rfl|rfl <;> unfold site bond at * <;> split_ifs at * <;>
    norm_num [tip,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at * <;> omega

theorem successor (n : Nat) (i : Fin (n+1)) :
    ((next i).val:ℤ)=(if i.val=n then 0 else (i.val:ℤ)+1) := by
  have endp : i=Fin.last n ↔ i.val=n := by rw [Fin.ext_iff]; rfl
  simp only [next,Fin.val_add_one,endp]
  split_ifs <;> simp

def rectangle (k : Nat) (hk : 2≤k) : CycleLattice132.Ring (2*k+3) where
  site i := site k i.val
  bond i := bond k i.val
  sites_inj := by
    intro i j h
    have hi := i.isLt; have hj := j.isLt
    exact Fin.ext (by exact_mod_cast ((distinct (k:ℤ) i.val j.val (by omega) (by omega)
      (by omega) (by omega) (by omega)).1 h))
  bonds_inj := by
    intro i j h
    have hi := i.isLt; have hj := j.isLt
    exact Fin.ext (by exact_mod_cast ((distinct (k:ℤ) i.val j.val (by omega) (by omega)
      (by omega) (by omega) (by omega)).2 h))
  ends := by
    intro i
    have hi := i.isLt
    have eqn : ((next i).val:ℤ)=advance k i.val := by
      rw [successor]; unfold advance
      split_ifs <;> omega
    dsimp only
    rw [eqn]
    exact endpoints (k:ℤ) i.val (by omega) (by omega) (by omega)
  induced := by
    intro e h
    obtain ⟨l,r⟩ := (edge_mem _ _).mp h
    obtain ⟨i,_,ei⟩ := Finset.mem_image.mp l
    obtain ⟨j,_,ej⟩ := Finset.mem_image.mp r
    rcases e with ⟨v,d⟩
    change site k i.val=v at ei
    subst v
    have hi := i.isLt; have hj := j.isLt
    obtain left|right := chords (k:ℤ) i.val j.val d (by omega) (by omega) (by omega)
      (by omega) (by omega) ej.symm
    · exact ⟨i,left⟩
    · exact ⟨j,right⟩

theorem actual (w : ℝ) (k : Nat) (hk : 2≤k) :
    (∑ s∈(carrier (rectangle k hk)).powerset,w^CubicSupport131.per s)=
      (plus w)^(2*k+4)+(minus w)^(2*k+4) :=
  (partition w (rectangle k hk)).trans (exact_trace w (2*k+4))

end
end CycleRectangle132
