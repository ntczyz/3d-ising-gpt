import Degree103
import Isolated105

namespace CoreGeometry105
open Incident102 (Edge tip)
open Sparse57 (Point)
open BigOperators Finset
abbrev Plane := ℤ × ℤ

def axial (i : ℕ) (z : Plane) : Edge := (((i:ℤ),z),0)
def lateral (i : ℕ) (a b : Plane) : Edge :=
  if a.1=b.1 then (((i:ℤ),a.1,min a.2 b.2),2) else (((i:ℤ),min a.1 b.1,a.2),1)
def unit (a b : Plane) := |a.1-b.1|+|a.2-b.2|=1

theorem lateral_spec (i : ℕ) (a b : Plane) (h : unit a b) :
    Degree103.connects (lateral i a b) ((i:ℤ),a) ((i:ℤ),b) := by
  rcases a with ⟨a,y⟩
  rcases b with ⟨b,z⟩
  simp only [unit,abs,sup_eq_max] at h
  unfold lateral Degree103.connects
  split_ifs <;> simp [tip] <;> omega

def occupied (d : ℕ) (z : ℕ → Plane) :=
  (Finset.range (d+1)).filter (fun i => z i ≠ z (i+1))
def core (d : ℕ) (z : ℕ → Plane) :=
  (Finset.range d).image (fun i => axial i (z (i+1))) ∪
  (occupied d z).image (fun i => lateral i (z i) (z (i+1)))

theorem lateral_tag (i : ℕ) (a b : Plane) :
    (lateral i a b).1.1=(i:ℤ) ∧ (lateral i a b).2≠0 := by
  unfold lateral; split_ifs <;> simp

theorem reads_axial (d i : ℕ) (p : Plane) (z : ℕ → Plane) :
    axial i p ∈ core d z ↔ i<d ∧ p=z (i+1) := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with ha|hl
    · obtain ⟨j,hj,e⟩ := Finset.mem_image.mp ha
      have ed : j=i := by simpa only [axial,Nat.cast_inj] using congrArg (fun (e : Edge) => e.1.1) e
      subst j
      exact ⟨Finset.mem_range.mp hj,(congrArg (fun (e : Edge) => e.1.2) e).symm⟩
    · obtain ⟨j,_,e⟩ := Finset.mem_image.mp hl
      exact ((lateral_tag j _ _).2 (congrArg Prod.snd e)).elim
  · rintro ⟨hi,rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)

theorem recover (d : ℕ) (z w : ℕ → Plane) (first : z 0=w 0) (last : z (d+1)=w (d+1))
    (same : core d z=core d w) (i : ℕ) (hi : i≤d+1) : z i=w i := by
  cases i with
  | zero => exact first
  | succ i =>
    by_cases h : i<d
    · have hz := (reads_axial d i (z (i+1)) z).2 ⟨h,rfl⟩
      rw [same] at hz
      exact ((reads_axial d i _ w).1 hz).2
    · have e : i=d := by omega
      subst i; exact last

theorem cardinal (d : ℕ) (z : ℕ → Plane) :
    (core d z).card=d+(occupied d z).card := by
  unfold core
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective,Finset.card_image_of_injective,Finset.card_range]
    · intro i j eq
      have h := congrArg (fun (e : Edge) => e.1.1) eq
      simpa only [(lateral_tag _ _ _).1,Nat.cast_inj] using h
    · intro i j eq
      simpa only [axial,Nat.cast_inj] using congrArg (fun (e : Edge) => e.1.1) eq
  · apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hf
    exact (lateral_tag j _ _).2 (congrArg Prod.snd eq)

def level (i : ℕ) (p : Plane) : Point := ((i:ℤ),p)
def nodes (d : ℕ) (z : ℕ → Plane) :=
  (Finset.range (d+1)).image (fun i => level i (z i)) ∪
  (Finset.range (d+1)).image (fun i => level i (z (i+1)))

theorem nodes_card (d : ℕ) (z : ℕ → Plane) : (nodes d z).card≤2*(d+1) := by
  unfold nodes
  apply (Finset.card_union_le _ _).trans
  have h := Finset.card_image_le (s:=Finset.range (d+1)) (f:=fun i => level i (z i))
  have g := Finset.card_image_le (s:=Finset.range (d+1)) (f:=fun i => level i (z (i+1)))
  simp only [Finset.card_range] at *
  omega

theorem ends_in_nodes (d : ℕ) (z : ℕ → Plane)
    (steps : ∀ i∈occupied d z,unit (z i) (z (i+1))) (e : Edge) (h : e∈core d z) :
    e.1∈nodes d z ∧ tip e∈nodes d z := by
  have enter (i) (hi : i≤d) : level i (z i)∈nodes d z :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
  have leave (i) (hi : i≤d) : level i (z (i+1))∈nodes d z :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
  rcases Finset.mem_union.mp h with t|t
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp t
    have hi' := Finset.mem_range.mp hi
    exact ⟨leave i (by omega),by simpa [axial,tip,level] using enter (i+1) (by omega)⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp t
    have hle : i≤d := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    rcases lateral_spec i _ _ (steps i hi) with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact ⟨enter i hle,leave i hle⟩
    · exact ⟨leave i hle,enter i hle⟩

theorem level_reach (d : ℕ) (z : ℕ → Plane)
    (steps : ∀ i∈occupied d z,unit (z i) (z (i+1))) (i : ℕ) (hi : i≤d) :
    let R := Isolated105.Reach Prod.fst tip (core d z) (level 0 (z 0))
    R (level i (z i)) ∧ R (level i (z (i+1))) := by
  let R := Isolated105.Reach Prod.fst tip (core d z) (level 0 (z 0))
  have within (j : ℕ) (hj : j≤d) (h : R (level j (z j))) : R (level j (z (j+1))) := by
    by_cases eq : z j=z (j+1)
    · rw [←eq]; exact h
    · have occ : j∈occupied d z := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),eq⟩
      let e := lateral j (z j) (z (j+1))
      have he : e∈core d z := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,occ,rfl⟩)
      rcases lateral_spec j _ _ (steps j occ) with ⟨a,b⟩|⟨a,b⟩
      · change e.1=level j (z j) at a
        change tip e=level j (z (j+1)) at b
        rw [←b]
        exact Isolated105.Reach.forward e he (a.symm ▸ h)
      · change tip e=level j (z j) at b
        change e.1=level j (z (j+1)) at a
        rw [←a]
        exact Isolated105.Reach.backward e he (b.symm ▸ h)
  induction i with
  | zero => exact ⟨Isolated105.Reach.root,within 0 hi Isolated105.Reach.root⟩
  | succ j ih =>
    have hp := (ih (by omega)).2
    have he := (reads_axial d j (z (j+1)) z).2 ⟨by omega,rfl⟩
    have h : R (level (j+1) (z (j+1))) := by
      have t := Isolated105.Reach.forward _ he hp
      simpa [R,level,axial,tip] using t
    exact ⟨h,within _ hi h⟩

theorem rooted (d : ℕ) (z : ℕ → Plane) (steps : ∀ i∈occupied d z,unit (z i) (z (i+1))) :
    Isolated105.Rooted Prod.fst tip (core d z) (level 0 (z 0)) := by
  intro e he
  rcases Finset.mem_union.mp (ends_in_nodes d z steps e he).1 with h|h
  · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
    rw [←eq]; exact (level_reach d z steps i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
    rw [←eq]; exact (level_reach d z steps i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2

theorem exactly_nodes (d : ℕ) (z : ℕ → Plane) (steps : ∀ i∈occupied d z,unit (z i) (z (i+1)))
    (p : Point) : Isolated105.Reach Prod.fst tip (core d z) (level 0 (z 0)) p ↔ p∈nodes d z := by
  constructor
  · intro h
    induction h with
    | root => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0,by simp,rfl⟩)
    | forward e he _ _ => exact (ends_in_nodes d z steps e he).2
    | backward e he _ _ => exact (ends_in_nodes d z steps e he).1
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (level_reach d z steps i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (level_reach d z steps i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2

end CoreGeometry105
