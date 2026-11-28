import PlaneSplit131

namespace SlabOrder131
open scoped BigOperators
open LowerDim131 PlaneSplit131 RodCorrection131 CatalogValue131 Place131 Catalogue131
open CubicSupport131 AnimalSize131
open Orbit131 (weight)
noncomputable section

def wide (r : ℕ) (s : Finset Sparse57.Point) := r<dim X s ∧ r<dim Y s ∧ r<dim Z s
def missing (r k : ℕ) := by
  classical exact ∑ s∈catalog k, if wide r s then weight k s else 0
def order (r : ℕ) := 12*r+6
def slabs (r n : ℕ) (p : ℕ → ℕ → ℕ → ℝ) :=
  let u:=r-1
  p u n n+p n u n+p n n u-(p n u u+p u n u+p u u n)+p u u u

theorem count_once (r n x y z : ℕ) (w : ℝ) (hr : 0<r) (hx : x≤n+1) (hy : y≤n+1) (hz : z≤n+1) :
    slabs r n (fun a b c => included x y z a b c w)+
      (if r<x ∧ r<y ∧ r<z then w else 0)=w := by
  simp only [slabs,included,show r-1+1=r by omega,hx,hy,hz,true_and,and_true]
  by_cases a : x≤r <;> by_cases b : y≤r <;> by_cases c : z≤r <;>
    simp [a,b,c,show (r<x ↔ ¬x≤r) by omega,show (r<y ↔ ¬y≤r) by omega,
      show (r<z ↔ ¬z≤r) by omega]

theorem split_all (r k n : ℕ) (hr : 0<r) (room : k<4*n+10) :
    slabs r n (project (energy k))+missing r k = 3*(CubicBranch130.coeff k:ℝ) := by
  classical
  rw [←ShapeLimit131.bulk]
  let inc := fun (s : Finset Sparse57.Point) (a b c : ℕ) =>
    included (dim X s) (dim Y s) (dim Z s) a b c (weight k s)
  have dist : slabs r n (project (energy k))=∑ s∈catalog k,slabs r n (inc s) := by
    simp only [slabs,project_shapes,inc,included,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [dist,missing,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨ne,_,limit⟩ := mem_catalog.mp hs
  have hx := dim_pos s ne X
  have hy := dim_pos s ne Y
  have hz := dim_pos s ne Z
  have cap : 4*(dim X s+dim Y s+dim Z s)≤k+6 := by simpa only [dim,dif_pos ne] using limit
  have idn := count_once r n (dim X s) (dim Y s) (dim Z s) (weight k s) hr (by omega) (by omega) (by omega)
  by_cases w : wide r s
  · rw [if_pos w]; unfold wide at w; rwa [if_pos w] at idn
  · rw [if_neg w]; unfold wide at w; rwa [if_neg w] at idn

theorem no_earlier (r k : ℕ) (hk : k<order r) : missing r k=0 := by
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨ne,_,cap⟩ := mem_catalog.mp hs
  apply if_neg
  simp only [wide,dim,dif_pos ne]
  unfold order at hk
  omega

theorem cost_bound {s : Finset Sparse57.Point} (g : Grow s) :
    4*(dim X s+dim Y s+dim Z s)≤per s+6 := by
  have v:=layer_bound s g
  rw [layer_card s g 0,layer_card s g 1,layer_card s g 2] at v
  simpa only [dim,dif_pos (inhabited g)] using v

theorem frontier {r : ℕ} {s : Finset Sparse57.Point} (hs : s∈catalog (order r)) (w : wide r s)
    (nz : weight (order r) s≠0) : Grow s ∧ per s=order r := by
  obtain ⟨ne,_,_⟩ := mem_catalog.mp hs
  have grow := grow_nonzero ne (Finset.Subset.rfl (s:=s)) (order r) nz
  have lo := cost_bound grow
  have hi : per s≤order r := le_of_not_gt (fun bad => nz (CubicSupport131.cost_cutoff s s _ bad))
  exact ⟨grow,by unfold order wide at *; omega⟩
end
end SlabOrder131
