import Fold164GrayCount
open Fold160 Finset Classical Function
open scoped BigOperators
noncomputable section
namespace Fold164.Gray
variable {n : ℕ}

theorem low_pin (i : Fin n) : low i = pin (Ioi i) (target i) := by
  funext x
  exact propext (by simp [pin,low,target])

theorem low_card (i : Fin n) : size (low i) = 2^(i.val+1) := by
  rw [low_pin]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^(Ioi i).card by positivity)
  rw [density,←pow_add,Fin.card_Ioi,show n-1-i.val+(i.val+1)=n by omega]

theorem low_project (i h : Fin n) :
    size (projected h (low i)) = if i<h then 2 * 2^(i.val+1) else 2^(i.val+1) := by
  by_cases e : i<h
  · rw [if_pos e,←low_card,low_pin,proj_pin]
    have mem := mem_Ioi.mpr e
    simpa [insert_erase mem] using twice ((Ioi i).erase h) (target i) h (not_mem_erase _ _)
  · rw [if_neg e,←low_card,low_pin,proj_pin,erase_eq_of_not_mem (by simpa using e)]

def field : List (Fin n) → Node n → Prop
  | [],_ => False
  | h::l,x => allLifts h (field l) x ∨ after l (edge h) (update x h false)

theorem seam (l : List (Fin n)) (h : Fin n) (x : Node n) :
    after l (edge h) (update x h false) ↔ stop l ≤ h.val ∧ low h x := by
  rw [edge_shape,stop_iff]
  have e : low h (update x h false) ↔ low h x := by
    constructor
    · exact fun g j hj => by simpa [hj.ne'] using g j hj
    · exact fun g j hj => by simpa [hj.ne'] using g j hj
  simp [edge,e]

theorem field_shape (l : List (Fin n)) :
    (stop l=0 ∧ field l=(fun _ => False)) ∨
      ∃ i : Fin n,stop l=i.val+1 ∧ field l=low i := by
  induction l with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons h l ih =>
    right
    rcases ih with ⟨s,f⟩|⟨i,s,f⟩
    · refine ⟨h,by simp [stop,s],?_⟩
      funext x
      simp only [field,seam,s,f,allLifts]
      simp
    · by_cases a : i<h
      · refine ⟨h,by rw [stop,s,max_eq_left (by omega)],?_⟩
        funext x
        have z : stop l≤h.val := by omega
        simp only [field,seam,z,f,low_pin,lift_pin,mem_Ioi,a]
        simp
      · refine ⟨i,by rw [stop,s,max_eq_right (by omega)],?_⟩
        funext x
        have z : ¬stop l≤h.val := by omega
        simp only [field,seam,z,f,low_pin,lift_pin,mem_Ioi,a]
        simp

theorem touched (l : List (Fin n)) (e : l ≠ []) :
    ∃ i : Fin n,stop l=i.val+1 ∧ field l=low i := by
  rcases field_shape l with ⟨s,_⟩|q
  · cases l with
    | nil => contradiction
    | cons h l => simp [stop] at s
  · exact q

theorem field_mass (l : List (Fin n)) (e : l ≠ []) : size (field l) = 2^(stop l) := by
  obtain ⟨i,s,f⟩ := touched l e
  rw [f,low_card,s]

theorem projected_field (l : List (Fin n)) (e : l ≠ []) (h : Fin n) :
    size (projected h (field l)) =
      if stop l ≤ h.val then 2*2^(stop l) else 2^(stop l) := by
  obtain ⟨i,s,f⟩ := touched l e
  rw [f,low_project,s]
  rfl

#print axioms field_shape
#print axioms field_mass
#print axioms projected_field
end Fold164.Gray
