import Place131
import Orbit131

namespace RodTransfer131
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131 Place131 Linked131 PowerSeries
open scoped BigOperators
noncomputable section

def p (n : ℕ) : Point := (n,1,1)
def rod (n : ℕ) := brick n 1 1
theorem rod_mem (n : ℕ) (x y z : ℤ) : (x,y,z)∈rod n ↔ 1≤x ∧ x≤n ∧ y=1 ∧ z=1 := by
  change (x,y,z)∈PhysicalSupport131.region (n+1) 2 2 ↔ _
  rw [PhysicalSupport131.region_spec]
  push_cast
  omega
theorem fresh (n : ℕ) : p (n+1)∉rod n := by simp [p,rod_mem]
theorem rod_step (n : ℕ) : rod (n+1)=rod n∪{p (n+1)} := by
  ext ⟨x,y,z⟩
  simp only [rod_mem,Finset.mem_union,Finset.mem_singleton,p,Prod.mk.injEq,Nat.cast_add,Nat.cast_one]
  omega

theorem toggling {s : Finset Point} {q : Point} (off : q∉s) :
    per (insert q s)+2*((boundary s∩boundary {q}).card)=per s+per {q} := by
  have split : boundary (insert q s)=
      (boundary s \ boundary {q}) ∪ (boundary {q} \ boundary s) := by
    ext e
    simp only [Finset.mem_union,Finset.mem_sdiff,mem_boundary,Finset.mem_insert,Finset.mem_singleton]
    by_cases a : e.1=q <;> by_cases b : tip e=q <;> simp_all
  have dis : Disjoint (boundary s \ boundary {q}) (boundary {q} \ boundary s) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp hf).1
  unfold per
  rw [split,Finset.card_union_of_disjoint dis]
  have h := Finset.card_sdiff_add_card_inter (boundary s) (boundary {q})
  have g := Finset.card_sdiff_add_card_inter (boundary {q}) (boundary s)
  rw [Finset.inter_comm] at g
  omega

theorem single_per (q : Point) : per {q}=6 := by
  have shift : Orbit131.shift q {0}={q} := by simp [Orbit131.shift]
  rw [←shift,Orbit131.per_shift]
  decide

def star (q : Point) : Finset Edge :=
  {(q,0),(q,1),(q,2),(back q 0,0),(back q 1,1),(back q 2,2)}
theorem singletonStar (q : Point) : boundary {q}=star q := by
  have origin : boundary ({0}:Finset Point)=star 0 := by decide
  have sh : Orbit131.shift q {0}={q} := by simp [Orbit131.shift]
  rw [←sh,Orbit131.boundary_shift,origin]
  rcases q with ⟨i,j,k⟩
  simp [star,Orbit131.edgeShift,back,Prod.mk_add_mk,sub_eq_add_neg]

theorem shared (n : ℕ) (s : Finset Point) (hs : s⊆rod n) :
    boundary s∩boundary {p (n+1)} =
      if p n∈s then {(p n,0)} else ∅ := by
  have restrict (x y z : ℤ) (h : (x,y,z)∈s) := (rod_mem n x y z).mp (hs h)
  have outside (x y z : ℤ) (h : (n:ℤ)<x ∨ y≠1 ∨ z≠1) : (x,y,z)∉s :=
    fun mem => by have r := restrict x y z mem; omega
  have a (d : Fin 3) : (p (n+1),d)∉boundary s := by
    rw [mem_boundary,not_not]
    have h := outside (n+1) 1 1 (by omega)
    fin_cases d <;> simp only [p,Nat.cast_add,Nat.cast_one,tip] <;> norm_num <;>
      exact iff_of_false h (outside _ _ _ (by omega))
  have b : (back (p (n+1)) 1,1)∉boundary s := by
    rw [mem_boundary,not_not,tip_back]
    exact iff_of_false (outside _ _ _ (by simp [back,p])) (fun h => fresh n (hs h))
  have c : (back (p (n+1)) 2,2)∉boundary s := by
    rw [mem_boundary,not_not,tip_back]
    exact iff_of_false (outside _ _ _ (by simp [back,p])) (fun h => fresh n (hs h))
  have ux : back (p (n+1)) 0=p n := by simp [p,back]
  have line : (p n,0)∈boundary s ↔ p n∈s := by
    have tip_eq : tip (p n,0)=p (n+1) := by simp [tip,p]
    rw [mem_boundary,tip_eq,iff_false_intro (fun h => fresh n (hs h))]
    simp
  ext e
  rw [Finset.mem_inter,singletonStar]
  simp only [star,Finset.mem_insert,Finset.mem_singleton,ux]
  by_cases last : p n∈s
  · rw [if_pos last,Finset.mem_singleton]
    constructor
    · rintro ⟨he,h|h|h|h|h|h⟩ <;> subst e <;> tauto
    · rintro rfl
      exact ⟨line.mpr last,by tauto⟩
  · simp only [if_neg last,Finset.not_mem_empty,iff_false]
    rintro ⟨he,h|h|h|h|h|h⟩ <;> subst e <;> tauto

theorem per_step (n : ℕ) (s : Finset Point) (hs : s⊆rod n) :
    per (insert (p (n+1)) s)=per s+ (if p n∈s then 4 else 6) := by
  have h := toggling (q:=p (n+1)) (fun mem => fresh n (hs mem))
  rw [single_per,shared n s hs] at h
  split_ifs at h ⊢ <;> simp at h <;> omega

theorem split (n : ℕ) (f : Finset Point → PowerSeries ℝ) :
    (∑ s∈(rod (n+1)).powerset,f s)=
      ∑ s∈(rod n).powerset,(f s+f (insert (p (n+1)) s)) := by
  change zeta f (rod (n+1))=_
  have dis : Disjoint (rod n) {p (n+1)} := by simpa using fresh n
  have single (q : Point) : ({q}:Finset Point).powerset={∅,{q}} := by
    ext s
    simp only [Finset.mem_powerset,Finset.mem_insert,Finset.mem_singleton]
    by_cases h : q∈s
    · exact ⟨fun sub => Or.inr (Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr h)),
          fun eqn => by rcases eqn with rfl|rfl <;> simp⟩
    · constructor
      · intro sub
        left
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro j hj
        exact h (Finset.mem_singleton.mp (sub hj) ▸ hj)
      · rintro (rfl|rfl) <;> simp
  rw [rod_step,Connected131.split_sum f dis,single]
  apply Finset.sum_congr rfl
  intro s _
  change (∑ y∈({∅,{p (n+1)}}:Finset (Finset Point)),f (s∪y))=_
  have ne : (∅ : Finset Point) ≠ {p (n+1)} := fun e =>
    Finset.not_mem_empty (p (n+1)) (e ▸ Finset.mem_singleton_self _)
  rw [Finset.sum_insert (by simpa using ne),Finset.sum_singleton,Finset.union_empty]
  have fill : s ∪ {p (n+1)} = insert (p (n+1)) s := by ext v; simp [or_comm]
  rw [fill]

abbrev q (n : ℕ) := Q per (rod n)
def A (n : ℕ) : PowerSeries ℝ :=
  ∑ s∈(rod n).powerset,if p n∈s then 0 else PowerSeries.X^(per s)
def B (n : ℕ) : PowerSeries ℝ :=
  ∑ s∈(rod n).powerset,if p n∈s then PowerSeries.X^(per s) else 0

theorem states (n : ℕ) : q n=A n+B n := by
  unfold q Q A B
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : p n∈s <;> simp [h]

theorem step_A (n : ℕ) : A (n+1)=q n := by
  unfold A q Q
  rw [split]
  apply Finset.sum_congr rfl
  intro s hs
  simp [show p (n+1)∉s from fun h => fresh n (Finset.mem_powerset.mp hs h)]

theorem step_B (n : ℕ) : B (n+1)=PowerSeries.X^6*A n+PowerSeries.X^4*B n := by
  unfold B A
  rw [split,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have sub := Finset.mem_powerset.mp hs
  have off : p (n+1)∉s := fun h => fresh n (sub h)
  by_cases last : p n∈s <;> simp [off,last,per_step n s sub,pow_add,mul_comm]

theorem recurrence (n : ℕ) : q (n+2)=(1+PowerSeries.X^4)*q (n+1)
    -(PowerSeries.X^4-PowerSeries.X^6)*q n := by
  rw [states (n+2),step_A,step_B,step_A]
  have key : B (n+1)=q (n+1)-q n := by rw [states (n+1),step_A]; ring
  rw [key]
  ring

theorem initial : q 0=1 ∧ q 1=1+PowerSeries.X^6 := by
  have empty : rod 0=∅ := by decide
  have ground0 := (ground ∅).2 rfl
  have base : A 0=1 ∧ B 0=0 := by simp [A,B,empty,ground0]
  have q0 : q 0=1 := by rw [states,base.1,base.2,add_zero]
  exact ⟨q0,by rw [states 1,show 1=0+1 by rfl,step_A,step_B,q0,base.1,base.2]; ring⟩

/-- The energy observable required by the cubic difference formula is obtained
from the same two-state partition, including its exact normalization. -/
theorem rod_energy (n : ℕ) :
    F per (rod n)=2*Pressure131.E (q n)*(q n)⁻¹ := by
  change F per (PhysicalSupport131.region (n+1) 2 2) =
    2*Pressure131.E (Q per (PhysicalSupport131.region (n+1) 2 2))*
      (Q per (PhysicalSupport131.region (n+1) 2 2))⁻¹
  rw [PhysicalSupport131.physical_F,PhysicalSupport131.physical_Q]
  rfl

end
end RodTransfer131
