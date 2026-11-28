import CoreGeometry105
import Return100

namespace CoreParity105
open CoreGeometry105
open Incident102 (Edge tip)
open SourceTrail105 (Valid)
open Sparse57 (Point)
open Finset

theorem start (p : Point) : Valid Prod.fst tip ∅ p p := by
  intro v
  simp [GraphSources105.ends,GraphSources105.deg]

theorem extend (H : Finset Edge) (e : Edge) (x p q : Point)
    (conn : Degree103.connects e p q) (fresh : e∉H) (h : Valid Prod.fst tip H x p) :
    Valid Prod.fst tip (insert e H) x q := by
  intro v
  have add : GraphSources105.deg Prod.fst tip (insert e H) v = GraphSources105.ends e.1 (tip e) v + GraphSources105.deg Prod.fst tip H v := by
    simp [GraphSources105.deg,Finset.sum_insert,fresh]
  rw [add]
  have eq : GraphSources105.ends x q v + (GraphSources105.ends e.1 (tip e) v + GraphSources105.deg Prod.fst tip H v) =
      (GraphSources105.ends x p v + GraphSources105.deg Prod.fst tip H v) + 2*(if v=q then 1 else 0) := by
    rcases conn with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> unfold GraphSources105.ends <;> ring
  rw [eq]
  exact (h v).add ⟨_,two_mul _⟩

def layer (i : ℕ) (z : ℕ → Plane) (H : Finset Edge) :=
  if z i=z (i+1) then H else insert (lateral i (z i) (z (i+1))) H

theorem followed (i : ℕ) (z : ℕ → Plane) (H : Finset Edge) (x : Point)
    (h : Valid Prod.fst tip H x (level i (z i)))
    (step : z i≠z (i+1) → unit (z i) (z (i+1)))
    (fresh : lateral i (z i) (z (i+1)) ∉ H) :
    Valid Prod.fst tip (layer i z H) x (level i (z (i+1))) := by
  unfold layer
  split_ifs with eq
  · simpa only [←eq] using h
  · exact extend H _ _ _ _ (lateral_spec i _ _ (step eq)) fresh h

theorem first (z : ℕ → Plane) : core 0 z=layer 0 z ∅ := by
  by_cases h : z 0=z 1 <;> simp [core,occupied,layer,h,Finset.filter_singleton]

theorem next (d : ℕ) (z : ℕ → Plane) :
    core (d+1) z=layer (d+1) z (insert (axial d (z (d+1))) (core d z)) := by
  have occ : occupied (d+1) z = if z (d+1)=z (d+1+1) then occupied d z else insert (d+1) (occupied d z) := by
    unfold occupied
    rw [Finset.range_succ (n:=d+1),Finset.filter_insert]
    by_cases h : z (d+1)=z (d+1+1) <;> simp [h]
  simp only [core,layer,occ,Finset.range_succ (n:=d),Finset.image_insert]
  split_ifs <;> ext e <;> simp only [Finset.image_insert,Finset.mem_union,Finset.mem_insert] <;> tauto

theorem height (d : ℕ) (z : ℕ → Plane) (e : Edge) (he : e∈core d z) : e.1.1 ≤ (d:ℤ) := by
  rcases Finset.mem_union.mp he with h|h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    change (i:ℤ)≤d
    have ht := Finset.mem_range.mp hi
    omega
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    rw [(lateral_tag _ _ _).1]
    have ht := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega

theorem parity (d : ℕ) (z : ℕ → Plane) (steps : ∀ i∈occupied d z,unit (z i) (z (i+1))) :
    Valid Prod.fst tip (core d z) (level 0 (z 0)) (level d (z (d+1))) := by
  induction d with
  | zero =>
    rw [first]
    exact followed 0 z ∅ _ (start _) (fun h => steps 0 (Finset.mem_filter.mpr ⟨by simp,h⟩)) (by simp)
  | succ d ih =>
    have prev := ih (fun i hi => steps i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)),(Finset.mem_filter.mp hi).2⟩))
    rw [next]
    apply followed
    · apply extend _ _ _ _ _ _ _ prev
      · apply Or.inl
        simp [level,axial,tip]
      · simp [reads_axial]
    · intro h
      exact steps _ (Finset.mem_filter.mpr ⟨by simp,h⟩)
    · intro he
      rcases Finset.mem_insert.mp he with eq|mem
      · exact (lateral_tag _ _ _).2 (congrArg Prod.snd eq)
      · have ht := height d z _ mem
        rw [(lateral_tag _ _ _).1] at ht
        omega

abbrev Choice := Option (Bool × Bool)
def move : Choice → Plane
  | none => 0
  | some (a,b) => Return100.step a b

theorem move_injective : Function.Injective move := by decide

def schedule (d : ℕ) (f : Fin (d+1) → Choice) (i : ℕ) : Plane :=
  ∑ j : Fin (d+1), if j.val<i then move (f j) else 0

theorem origin (d : ℕ) (f : Fin (d+1) → Choice) : schedule d f 0=0 := by simp [schedule]
theorem finish (d : ℕ) (f : Fin (d+1) → Choice) : schedule d f (d+1)=∑ j,move (f j) := by
  simp [schedule,Fin.isLt]

theorem step (d : ℕ) (f : Fin (d+1) → Choice) (i : Fin (d+1)) :
    schedule d f (i.val+1)=schedule d f i.val+move (f i) := by
  unfold schedule
  have eq (j : Fin (d+1)) :
      (if j.val<i.val+1 then move (f j) else 0) =
        (if j.val<i.val then move (f j) else 0)+(if j=i then move (f j) else 0) := by
    by_cases h : j=i
    · subst j; simp
    · have ne := fun e => h (Fin.ext e)
      by_cases lt : j.val<i.val
      · simp [lt,h,Nat.lt_succ_of_lt lt]
      · have hh : ¬j.val<i.val+1 := by omega
        simp [lt,hh,h]
  simp only [eq,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem schedule_inj (d : ℕ) (f g : Fin (d+1) → Choice)
    (end_at : ∑ j,move (f j)=∑ j,move (g j))
    (h : core d (schedule d f)=core d (schedule d g)) : f=g := by
  have same := recover d (schedule d f) (schedule d g) (by simp [origin]) (by simpa only [finish] using end_at) h
  funext i
  apply move_injective
  have a := same i.val (Nat.le_of_lt i.isLt)
  have b := same (i.val+1) i.isLt
  rw [step,step,a] at b
  exact add_left_cancel b

theorem valid_steps (d : ℕ) (f : Fin (d+1) → Choice) (i : ℕ) (hi : i∈occupied d (schedule d f)) :
    unit (schedule d f i) (schedule d f (i+1)) := by
  obtain ⟨idx,ne⟩ := Finset.mem_filter.mp hi
  let j : Fin (d+1) := ⟨i,Finset.mem_range.mp idx⟩
  have eq : schedule d f (i+1)=schedule d f i+move (f j) := step d f j
  rw [eq] at ne ⊢
  cases ref : f j with
  | none => simp [ref,move] at ne
  | some c =>
    rcases c with ⟨a,b⟩
    cases a <;> cases b <;> simp [move,Return100.step,unit]

theorem source_schedule (d : ℕ) (f : Fin (d+1) → Choice) (closed : ∑ j,move (f j)=0) :
    Valid Prod.fst tip (core d (schedule d f)) (level 0 0) (level d 0) := by
  simpa only [origin,finish,closed] using parity d (schedule d f) (valid_steps d f)

end CoreParity105

