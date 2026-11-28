import BranchSigns132
import BranchAlgebra132
import WalkSector131

namespace BranchSectors132
open Sparse57 (Point)
open BranchSigns132 BranchBulk132 BranchPort132 BranchAlgebra132 DirectedFamily131
open Orbit131 (weight)
open scoped BigOperators
noncomputable section

def spoke (i : Fin 3) : Point := FiberSize131.point i 1 (0,0)
def pick (e : Sign) (i : Fin 3) : Bool := if i=0 then e.1 else if i=1 then e.2.1 else e.2.2

theorem arms_have (l : Lengths) (i : Fin 3) : spoke i∈shape3 l := by
  fin_cases i <;> simp [spoke,FiberSize131.point,shape3,TripodFamily131.mem]

theorem neighbor_grade (e : Sign) (l : Lengths) (i : Fin 3) :
    grade (reflect e l (spoke i))=grade (reflect e l (0:Point))+(if pick e i then 1 else -1)*(-1) := by
  fin_cases i
  · cases h : e.1 <;> simp [grade,reflect,spoke,FiberSize131.point,BranchSigns132.flip,pick,h] <;> ring
  · cases h : e.2.1 <;> simp [grade,reflect,spoke,FiberSize131.point,BranchSigns132.flip,pick,h] <;> ring
  · cases h : e.2.2 <;> simp [grade,reflect,spoke,FiberSize131.point,BranchSigns132.flip,pick,h]
    ring

theorem not_a_path (e : Sign) (l : Lengths) (w : List Dir) : tri e l≠path w := by
  intro eqn
  have collision : ∀ x : Fin 3 → Bool,∃ i j,i≠j ∧ x i=x j := by decide
  obtain ⟨i,j,ne,matchSign⟩ := collision (pick e)
  have member (d : Fin 3) : reflect e l (spoke d)∈path w := eqn ▸ Finset.mem_image_of_mem _ (arms_have l d)
  have sameGrade : grade (reflect e l (spoke i))=grade (reflect e l (spoke j)) := by
    rw [neighbor_grade,neighbor_grade,matchSign]
  have equal := DirectedRod131.injective_grade w (member i) (member j) sameGrade
  have original := Function.LeftInverse.injective (invol e l) equal
  have distinct : ∀ a b : Fin 3,spoke a=spoke b → a=b := by decide
  exact ne (distinct _ _ original)

def allShapes (k : ℕ) := (Finset.univ ×ˢ indices k).image BranchSigns132.shape
def sector (k : ℕ) := Catalogue131.catalog k∩allShapes k

theorem family_sum (k : ℕ) :
    (∑ s∈sector k,weight k s)=8*PowerSeries.coeff ℝ k (energy limitPort) := by
  have live {s : Finset Point} (hs : s∈allShapes k) (nz : weight k s≠0) : s∈Catalogue131.catalog k := by
    obtain ⟨⟨e,l⟩,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ne,corner0⟩ := BranchSigns132.normalized e l
    have hit := Catalogue131.shape_in_catalog _ ne nz
    simpa only [BranchSigns132.shape,Place131.shape,corner0,neg_zero,Place131.shift_zero] using hit
  have cover : (∑ s∈sector k,weight k s)=∑ s∈allShapes k,weight k s := by
    apply Finset.sum_subset (Finset.inter_subset_right _ _)
    intro s hs out
    by_contra nz
    exact out (Finset.mem_inter.mpr ⟨live hs nz,hs⟩)
  rw [cover,allShapes,Finset.sum_image (fun _ _ _ _ eqn => BranchSigns132.injective eqn),Finset.sum_product]
  have one (e : Sign) : (∑ l∈indices k,weight k (BranchSigns132.shape (e,l)))=
      PowerSeries.coeff ℝ k (energy limitPort) := by
    simp only [BranchSigns132.shape,same_weight,indices,Finset.sum_product]
    rw [←eliminated]
    exact BranchClosed132.resummed k k (by omega)
  simp only [one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  norm_num [Sign,Fintype.card_prod]

theorem separate (k : ℕ) : Disjoint (DirectedSector131.sector k) (sector k) := by
  apply Finset.disjoint_left.mpr
  intro s hw hs
  obtain ⟨_,w,path_s⟩ := DirectedSector131.selected.mp hw
  obtain ⟨⟨e,l⟩,_,star_s⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hs).2
  exact not_a_path e l w (star_s.trans path_s.symm)

def rest (k : ℕ) := ∑ s∈Catalogue131.catalog k \ (DirectedSector131.sector k∪sector k),weight k s

theorem combined (N k : ℕ) (mature : k<4*N+10) :
    3*(CubicBranch130.coeff k:ℝ)=PowerSeries.coeff ℝ k (RodBranch131.gain (WalkProduct131.product N))+
      8*PowerSeries.coeff ℝ k (energy limitPort)+rest k := by
  have within : DirectedSector131.sector k∪sector k⊆Catalogue131.catalog k := by
    apply Finset.union_subset
    · exact fun _ hs => (DirectedSector131.selected.mp hs).1
    · exact Finset.inter_subset_left _ _
  rw [WalkSector131.resums N k mature,←family_sum,←Finset.sum_union (separate k),←ShapeLimit131.bulk]
  unfold rest
  rw [add_comm,Finset.sum_sdiff within]

end
end BranchSectors132
