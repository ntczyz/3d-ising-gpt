import Fold161Source
open Finset Tile148 Classical Fold160
open scoped BigOperators
noncomputable section
namespace Fold161
variable {n : ℕ}

def allowed (n : ℕ) := (univ : Finset (Key n)).filter (fun e => e.2≠none)

theorem allowed_iff (S : Finset (Key n)) : S∈(allowed n).powerset ↔ strip S=S := by
  rw [mem_powerset,strip,filter_eq_self]
  simp [allowed,Finset.subset_iff]

theorem reduced (p : ArrayC (n+1)) :
    Z p = ∑ S ∈ (allowed n).powerset, (2:ℝ)^Fintype.card (Node n) * Z (adjust p (complete S)) := by
  rw [one,←sum_filter]
  apply sum_bij' (fun T _ => strip T) (fun S _ => complete S)
  · intro T _
    rw [allowed_iff]
    simp [strip,filter_filter]
  · intro S h
    exact mem_filter.mpr ⟨mem_univ _,valid S ((allowed_iff S).mp h)⟩
  · intro T h
    exact redo T (mem_filter.mp h).2
  · intro S h
    rw [undo,(allowed_iff S).mp h]
  · intro T h
    rw [redo T (mem_filter.mp h).2]

def support (p : ArrayC (n+1)) := (allowed n).filter
  (fun e => live (lower p false e) (lower p true e) ≠ (0,0))

theorem dead (p : ArrayC n) (e : Key n) (h : p e = (0,0)) : Z p=0 := by
  apply sum_eq_zero
  intro x _
  exact prod_eq_zero (mem_univ e) (by simp [h,Fold160.val])

theorem branch (p : ArrayC (n+1)) :
    Z p = ∑ S ∈ (support p).powerset, (2:ℝ)^Fintype.card (Node n) * Z (adjust p (complete S)) := by
  rw [reduced]
  symm
  apply sum_subset (powerset_mono.mpr (filter_subset _ _))
  intro S h k
  rw [mem_powerset] at h k
  obtain ⟨e,he,hg⟩ := not_subset.mp k
  have g : e.2 ≠ none := (mem_filter.mp (h he)).2
  have z : live (lower p false e) (lower p true e) = (0,0) := by
    by_contra m
    exact hg (mem_filter.mpr ⟨h he,m⟩)
  have v : e ∈ complete S := by simp [complete,g,he]
  obtain ⟨i,_|j⟩ := e
  · exact (g rfl).elim
  · rw [dead _ (i,some j) (by simp only [adjust,update,if_pos v,z]),mul_zero]

#print axioms reduced
#print axioms branch
end Fold161
