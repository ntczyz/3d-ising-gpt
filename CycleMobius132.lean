import CycleLattice132
import RodInteraction131
namespace CycleMobius132
open Sparse57 (Point)
open Incident102 (Edge tip)
open CutCount131 CubicSupport131 CycleTrace132 CycleLattice132 Linked131 AnimalSize131
open RodInteraction131 (localE)
open Orbit131 (weight)
open scoped BigOperators
noncomputable section

def vertices (C : CycleLattice132.Ring n) (s : Finset Point) :=
  Finset.univ.filter fun i => C.site i∈s
def starts (C : CycleLattice132.Ring n) (s : Finset Point) :=
  Finset.univ.filter fun i => C.site i∈s ∧ C.site (next i)∈s

theorem vertex_image (C : CycleLattice132.Ring n) {s : Finset Point} (hs : s⊆carrier C) :
    (vertices C s).image C.site=s := by
  ext p; constructor
  · rintro h; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h; exact (Finset.mem_filter.mp hi).2
  · intro h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hs h)
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem edge_image (C : CycleLattice132.Ring n) {s : Finset Point} (hs : s⊆carrier C) :
    (starts C s).image C.bond=edges s := by
  have ok (i : Fin (n+1)) : i∈starts C s ↔ C.bond i∈edges s := by
    rcases C.ends i with ⟨e,t⟩|⟨e,t⟩ <;> simp [starts,edge_mem,e,t,and_comm]
  ext e; constructor
  · intro h; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h; exact (ok i).mp hi
  · intro h; obtain ⟨i,rfl⟩ := C.induced e (edges_mono hs h)
    exact Finset.mem_image_of_mem _ ((ok i).mpr h)

theorem departure {V : Finset (Fin (n+1))} (inh : V.Nonempty) (pr : V≠Finset.univ) :
    ∃ i∈V,next i∉V := by
  by_contra! stay
  obtain ⟨u,hu⟩ := inh
  have upto (j : Nat) : u+(j:Fin (n+1))∈V := by
    induction j with
    | zero => simpa using hu
    | succ j ih => simpa only [next,Nat.cast_succ,add_assoc] using stay _ ih
  apply pr
  apply Finset.eq_univ_of_forall
  intro i
  simpa using upto (i-u).val

theorem tree_edges (C : CycleLattice132.Ring n) {s : Finset Point} (hs : s⊆carrier C)
    (proper : s≠carrier C) (g : Grow s) : (edges s).card+1=s.card := by
  have vi := vertex_image C hs
  have ei := edge_image C hs
  have vcard := congrArg Finset.card vi
  have ecard := congrArg Finset.card ei
  rw [Finset.card_image_of_injective _ C.sites_inj] at vcard
  rw [Finset.card_image_of_injective _ C.bonds_inj] at ecard
  have ne : (vertices C s).Nonempty := by
    obtain ⟨p,hp⟩ := inhabited g
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hs hp)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  have pr : vertices C s≠Finset.univ := by
    intro full
    rw [full] at vi
    exact proper vi.symm
  obtain ⟨i,hit,off⟩ := departure ne pr
  have strict : starts C s⊂vertices C s := by
    apply (Finset.ssubset_iff_of_subset ?_).mpr
    · refine ⟨i,hit,?_⟩
      intro both
      exact off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp both).2.2⟩)
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.1⟩
  have less := Finset.card_lt_card strict
  have lo := tree_bound g
  omega

def mark (C : CycleLattice132.Ring n) (s : Finset Point) (i : Fin (n+1)) : ℝ :=
  if C.site i∈s then 1 else 0
def del (C : CycleLattice132.Ring n) (i : Fin (n+1)) := (carrier C).erase (C.site i)
def delPair (C : CycleLattice132.Ring n) (i : Fin (n+1)) := (del C i).erase (C.site (next i))

theorem charges (C : CycleLattice132.Ring n) {s : Finset Point} (hs : s⊆carrier C) :
    (∑ i,mark C s i)=(s.card:ℝ) ∧
      (∑ i,mark C s i*mark C s (next i))=((edges s).card:ℝ) := by
  have v := congrArg Finset.card (vertex_image C hs)
  have e := congrArg Finset.card (edge_image C hs)
  rw [Finset.card_image_of_injective _ C.sites_inj] at v
  rw [Finset.card_image_of_injective _ C.bonds_inj] at e
  constructor
  · simpa [mark,vertices] using congrArg (fun a : Nat => (a:ℝ)) v
  · have both (i : Fin (n+1)) :
        mark C s i*mark C s (next i)=(if C.site i∈s ∧ C.site (next i)∈s then 1 else 0 : ℝ) := by
      by_cases a : C.site i∈s <;> by_cases b : C.site (next i)∈s <;> simp [mark,a,b]
    simp only [both,Finset.sum_boole]
    exact_mod_cast e

theorem charge (C : CycleLattice132.Ring n) {s : Finset Point} (hs : s⊆carrier C) :
    1-(∑ i : Fin (n+1),(1-mark C s i))+(∑ i : Fin (n+1),(1-mark C s i)*(1-mark C s (next i)))=
      1-(s.card:ℝ)+(edges s).card := by
  have rot : (∑ i,mark C s (next i))=∑ i,mark C s i :=
    Equiv.sum_comp (Equiv.addRight (1:Fin (n+1))) (mark C s)
  have exp (i : Fin (n+1)) : (1-mark C s i)*(1-mark C s (next i))=
      1-mark C s i-mark C s (next i)+mark C s i*mark C s (next i) := by ring
  simp only [exp,Finset.sum_sub_distrib,Finset.sum_add_distrib,rot,(charges C hs).1,(charges C hs).2]
  ring

theorem local_sum (U : Finset Point) (L : Fin (n+1) → Finset Point) (sub : ∀ i,L i⊆U) (k : Nat) :
    (∑ i,localE (L i) k)=∑ s∈U.powerset,∑ i,if s⊆L i then weight k s else 0 := by
  calc
    _ = ∑ i,∑ s∈U.powerset,if s⊆L i then weight k s else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [RodInteraction131.eval,restrict_sum _ (sub i)]
    _ = _ := Finset.sum_comm

theorem mobius (C : CycleLattice132.Ring n) (k : Nat) :
    localE (carrier C) k-(∑ i,localE (del C i) k)+(∑ i,localE (delPair C i) k)=
      weight k (carrier C) := by
  let U := carrier C
  have dsub (i) : del C i⊆U := Finset.erase_subset _ _
  have psub (i) : delPair C i⊆U := (Finset.erase_subset _ _).trans (dsub i)
  rw [local_sum U _ dsub,local_sum U _ psub,RodInteraction131.eval]
  change (∑ s∈U.powerset,weight k s)-_+_=_
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  have term (s : Finset Point) (hs : s⊆U) :
      weight k s-(∑ i,if s⊆del C i then weight k s else 0)+
        (∑ i,if s⊆delPair C i then weight k s else 0)=
        (1-(s.card:ℝ)+(edges s).card)*weight k s := by
    have one (i : Fin (n+1)) : (if s⊆del C i then weight k s else 0)=
        (1-mark C s i)*weight k s := by
      by_cases h : C.site i∈s <;> simp [del,Finset.subset_erase,hs,h,mark]
    have two (i : Fin (n+1)) : (if s⊆delPair C i then weight k s else 0)=
        (1-mark C s i)*(1-mark C s (next i))*weight k s := by
      by_cases h : C.site i∈s <;> by_cases j : C.site (next i)∈s <;>
        simp [delPair,del,Finset.subset_erase,hs,h,j,mark]
    rw [←charge C hs]
    simp only [one,two,←Finset.sum_mul]
    ring
  refine (Finset.sum_eq_single_of_mem U (Finset.mem_powerset.mpr Finset.Subset.rfl) ?_).trans ?_
  · intro s hs pr
    have sub := Finset.mem_powerset.mp hs
    rw [term s sub]
    by_cases nz : weight k s=0
    · simp [nz]
    · have ne : s.Nonempty := by
        by_contra no; exact nz (Finset.not_nonempty_iff_eq_empty.mp no ▸ Catalogue131.weight_empty k)
      have g := grow_nonzero ne (Finset.Subset.rfl (s:=s)) k nz
      have ec := tree_edges C sub pr g
      have zero : 1-(s.card:ℝ)+(edges s).card=0 := by exact_mod_cast (by omega : (1:ℤ)-s.card+(edges s).card=0)
      rw [zero,zero_mul]
  · have all (i : Fin (n+1)) : C.site i∈U := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have one (i) : ¬U⊆del C i := fun h => Finset.not_mem_erase _ _ (h (all i))
    have two (i) : ¬U⊆delPair C i := fun h => one i (h.trans (Finset.erase_subset _ _))
    simp [one,two]

end
end CycleMobius132
