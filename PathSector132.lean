import PathCatalogue132
import RingColumn132

namespace PathSector132
open Sparse57 (Point)
open AnimalSize131 (Adj)
open AllPaths132 (IsPath Model axial)
open RodTransfer131 (rod)
open Orbit131 (weight)
open scoped BigOperators
noncomputable section

theorem path_of_iso (n : ℕ) (s : Finset Point) (f : Point → Point)
    (inj : Set.InjOn f (s : Set Point))
    (adj : ∀ p∈s,∀ q∈s,Adj (f p) (f q) ↔ Adj p q)
    (img : s.image f=rod (n+1)) : IsPath s := by
  have pre (i : Fin (n+1)) : ∃ p,p∈s ∧ f p=axial i := by
    apply Finset.mem_image.mp
    rw [img,←AllPaths132.axial_rod]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  choose u member inverse using pre
  refine ⟨n,⟨⟨u,?_,?_,?_⟩⟩⟩
  · intro i j eqn
    apply AllPaths132.axial_inj
    rw [←inverse,←inverse,eqn]
  · ext p
    constructor
    · rintro h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact member i
    · intro hp
      have hp' := Finset.mem_image_of_mem f hp
      rw [img,←AllPaths132.axial_rod] at hp'
      obtain ⟨i,_,h⟩ := Finset.mem_image.mp hp'
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,inj (member _) hp ((inverse _).trans h)⟩
  · intro i j
    rw [←adj _ (member i) _ (member j),inverse,inverse,axial,axial,CycleArc132.axial]
    omega

theorem directed (w : List DirectedFamily131.Dir) : IsPath (DirectedFamily131.path w) :=
  path_of_iso w.length _ _ (DirectedRod131.injective w)
    (fun _ hp _ hq => DirectedRod131.adjacent w hp hq) (DirectedRod131.rod_image w)

theorem contains_directed (k : ℕ) : DirectedSector131.sector k⊆PathCatalogue132.sector k := by
  classical
  intro s hs
  obtain ⟨hc,w,rfl⟩ := DirectedSector131.selected.mp hs
  exact Finset.mem_filter.mpr ⟨hc,directed w⟩

theorem ring_free (k : ℕ) : Disjoint (PathCatalogue132.sector k) (CycleSector132.sector k) := by
  classical
  apply Finset.disjoint_left.mpr
  intro s a b
  obtain ⟨_,n,⟨C⟩⟩ := Finset.mem_filter.mp a
  obtain ⟨_,m,R,rfl⟩ := Finset.mem_filter.mp b
  have p := AllPaths132.perimeter C
  have r := AllPaths132.size C
  rw [CycleSector132.perimeter] at p
  rw [CycleSector132.size] at r
  omega

theorem no_three (C : Model n s) (p : Point) (hp : p∈s) (f : Fin 3 → Point)
    (hf : ∀ i,f i∈s) (inj : Function.Injective f) (touch : ∀ i,Adj p (f i)) : False := by
  have named {v : Point} (hv : v∈s) : ∃ i,C.site i=v := by
    rw [←C.cover] at hv
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv; exact ⟨i,hi⟩
  obtain ⟨i,rfl⟩ := named hp
  choose j hj using fun d => named (hf d)
  have cases2 (d : Fin 3) : i.val+1=(j d).val ∨ (j d).val+1=i.val :=
    (C.contact _ _).mp ((hj d).symm ▸ touch d)
  have pigeon : ∀ v : Fin 3 → Bool,∃ a b,a≠b ∧ v a=v b := by decide
  obtain ⟨a,b,neq,same⟩ := pigeon (fun d => decide (i.val+1=(j d).val))
  have ja := cases2 a
  have jb := cases2 b
  have cond : i.val+1=(j a).val ↔ i.val+1=(j b).val := by simpa using same
  have eqn : j a=j b := Fin.ext (by omega)
  exact neq (inj ((hj a).symm.trans ((congrArg C.site eqn).trans (hj b))))

theorem tri_free (k : ℕ) : Disjoint (PathCatalogue132.sector k) (BranchSectors132.sector k) := by
  classical
  apply Finset.disjoint_left.mpr
  intro s a b
  obtain ⟨_,n,⟨C⟩⟩ := Finset.mem_filter.mp a
  obtain ⟨⟨e,l⟩,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp b).2
  let f := BranchSigns132.reflect e l
  have orig : (0:Point)∈BranchBulk132.shape3 l := (TripodFamily131.mem _ _ _ _ _ _).mpr (by omega)
  have distinct : ∀ a b : Fin 3,BranchSectors132.spoke a=BranchSectors132.spoke b → a=b := by decide
  have tips (i : Fin 3) : Incident102.tip ((0:Point),i)=BranchSectors132.spoke i := by fin_cases i <;> decide
  apply no_three C (f 0) (Finset.mem_image_of_mem _ orig) (fun i => f (BranchSectors132.spoke i))
    (fun i => Finset.mem_image_of_mem _ (BranchSectors132.arms_have l i))
  · intro i j eqp; exact distinct i j ((Function.LeftInverse.injective (BranchSigns132.invol e l)) eqp)
  · intro i; rw [←tips]; exact BranchSigns132.along e l 0 i

def rest (k : ℕ) := ∑ s∈Catalogue131.catalog k \
  (PathCatalogue132.sector k∪BranchSectors132.sector k∪CycleSector132.sector k),weight k s

theorem combined (k : ℕ) :
    3*(CubicBranch130.coeff k:ℝ)=
      (∑ n∈Finset.range (k+1),((PathCatalogue132.paths n).card:ℝ)*weight k (rod (n+1)))+
      8*PowerSeries.coeff ℝ k (BranchAlgebra132.energy BranchPort132.limitPort)+
      (∑ n∈Finset.range (k+1),((RingCount132.rings n).card:ℝ)*JetDisk130.c (CyclePolynomial132.interaction n) k)+rest k := by
  classical
  let P:=PathCatalogue132.sector k
  let T:=BranchSectors132.sector k
  let R:=CycleSector132.sector k
  have pc : P⊆Catalogue131.catalog k := Finset.filter_subset _ _
  have tc : T⊆Catalogue131.catalog k := Finset.inter_subset_left _ _
  have rc : R⊆Catalogue131.catalog k := Finset.filter_subset _ _
  have tr : Disjoint T R := by
    apply Finset.disjoint_left.mpr
    intro s ht hr
    have excl := (Finset.mem_sdiff.mp (CycleSector132.subset_rest k hr)).2
    exact excl (Finset.mem_union_right _ ht)
  have single : (∑ s∈R,weight k s)=(∑ s∈R,JetDisk130.c (CyclePolynomial132.interaction s.card) k) :=
    Finset.sum_congr rfl fun _ hs => (RingColumn132.ring_value (Finset.mem_filter.mp hs).2 k).symm
  rw [←PathCatalogue132.column,←BranchSectors132.family_sum,←RingColumn132.column,←single,←ShapeLimit131.bulk]
  change _=(∑s∈P,weight k s)+(∑s∈T,weight k s)+(∑s∈R,weight k s)+_
  rw [←Finset.sum_union (tri_free k),←Finset.sum_union (Finset.disjoint_union_left.mpr ⟨ring_free k,tr⟩)]
  rw [rest,add_comm,Finset.sum_sdiff (Finset.union_subset (Finset.union_subset pc tc) rc)]

#print axioms contains_directed
#print axioms combined
end
end PathSector132
