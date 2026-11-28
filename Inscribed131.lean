import MinimalSector131
import MinimalProjection131
import CutCount131

namespace Inscribed131
open scoped BigOperators
open MinimalSector131 MinVolume131 AnimalSize131 CubicSupport131 SlabOrder131 SlabFailure131
open Place131 Catalogue131 CatalogValue131
noncomputable section

theorem tight_iff {s : Finset Sparse57.Point} (g : Grow s) :
    per s+6=4*spanSum s (inhabited g) ↔ s.card+2=spanSum s (inhabited g) := by
  have lo:=volume_lower g
  have positive:=sum_ge_three (inhabited g)
  constructor
  · intro h
    have inj:=MinimalProjection131.injective_span g h
    have high:=CutCount131.volume_upper g inj
    simp only [dim,dif_pos (inhabited g)] at high
    change s.card+2≤spanSum s (inhabited g) at high
    omega
  · intro size
    have h:=minimum_perimeter g (by omega)
    omega

theorem catalogue (r : ℕ) : firstShapes r=objects r := by
  classical
  apply Finset.Subset.antisymm _ (fun _ hs => realizes hs)
  intro s hs
  obtain ⟨sub,t⟩ := face_widths r hs
  obtain ⟨_,_,g,cost⟩ := Finset.mem_filter.mp hs
  obtain ⟨_,w⟩ := (widths (inhabited g)).mpr ⟨sub,t⟩
  have x : span s (inhabited g) X=r+1 := w 0
  have y : span s (inhabited g) Y=r+1 := w 1
  have z : span s (inhabited g) Z=r+1 := w 2
  have sum : spanSum s (inhabited g)=(r+1)*3 := by
    unfold spanSum; rw [x,y,z]; omega
  have eqn := (tight_iff g).mp (by rw [cost,sum]; unfold order; omega)
  exact (members r s).mpr ⟨sub,by omega,g,t⟩

/-- The first error in the slab rule counts minimum-volume, oriented inscribed polycubes. -/
theorem residual (r n : ℕ) (hr : 0<r) (room : order r<4*n+10) :
    (CubicBranch130.coeff (order r):ℝ)-
      slabs r n (LowerDim131.project (RodCorrection131.energy (order r)))/3 =
    (objects r).card*(2*(order r:ℝ))/3 := by
  have h:=SlabOrder131.split_all r (order r) n hr room
  rw [first_count,catalogue] at h
  linarith only [h]
end
end Inscribed131
