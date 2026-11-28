import SlabOrder131
import LeadingAnimal131
import TripodFamily131

namespace SlabFailure131
open scoped BigOperators
open SlabOrder131 Catalogue131 Place131 CatalogValue131 AnimalSize131 CubicSupport131
open Orbit131 (weight)
noncomputable section

def firstShapes (r : ℕ) := by
  classical exact (catalog (order r)).filter (fun s => wide r s ∧ Grow s ∧ per s=order r)

theorem first_count (r : ℕ) :
    missing r (order r)=(firstShapes r).card*(2*(order r:ℝ)) := by
  classical
  have term (s : Finset Sparse57.Point) (hs : s∈catalog (order r)) :
      (if wide r s then weight (order r) s else 0)=
      (if wide r s ∧ Grow s ∧ per s=order r then 2*(order r:ℝ) else 0) := by
    by_cases h : wide r s
    · rw [if_pos h]
      by_cases g : Grow s ∧ per s=order r
      · rw [if_pos ⟨h,g⟩,←g.2,LeadingAnimal131.leading g.1]
      · rw [if_neg (fun t => g t.2)]
        by_contra nz
        exact g (frontier hs h nz)
    · rw [if_neg h,if_neg (fun t => h t.1)]
  change (∑ s∈catalog (order r),_)=_
  rw [Finset.sum_congr rfl term,←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,firstShapes]

theorem witness (r : ℕ) : TripodFamily131.T r ∈ firstShapes r := by
  classical
  let s:=TripodFamily131.T r
  have ne:=TripodFamily131.nonempty r
  obtain ⟨a,b,c⟩ := TripodFamily131.spans r
  have cat : s∈catalog (order r) := mem_catalog.mpr
    ⟨ne,TripodFamily131.normalized r,by rw [a,b,c]; unfold order; omega⟩
  rw [firstShapes,Finset.mem_filter]
  refine ⟨cat,?_,TripodFamily131.grows r,TripodFamily131.perimeter r⟩
  simp only [wide,dim,dif_pos ne,a,b,c]
  omega

theorem lower (r : ℕ) : 2*(order r:ℝ)≤missing r (order r) := by
  have h := Finset.card_pos.mpr ⟨_,witness r⟩
  have one : (1:ℝ)≤(firstShapes r).card := by exact_mod_cast h
  rw [first_count]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right one (by positivity : 0≤2*(order r:ℝ))

/-- Every fixed thickness has a first incorrect coefficient for this slab inclusion-exclusion rule. -/
theorem obstruction (r n : ℕ) (hr : 0<r) (room : order r<4*n+10) :
    (∀ k<order r,slabs r n (LowerDim131.project (RodCorrection131.energy k))/3=
      (CubicBranch130.coeff k:ℝ)) ∧
    2*(order r:ℝ)/3≤(CubicBranch130.coeff (order r):ℝ)-
      slabs r n (LowerDim131.project (RodCorrection131.energy (order r)))/3 := by
  constructor
  · intro k hk
    have h:=SlabOrder131.split_all r k n hr (by omega)
    rw [no_earlier r k hk,add_zero] at h
    rw [h]; ring
  · have h:=SlabOrder131.split_all r (order r) n hr room
    linarith only [h,lower r]
end
end SlabFailure131
