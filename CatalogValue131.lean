import Fourteen131
import Catalogue131

namespace CatalogValue131
open Sparse57 (Point)
open CubicSupport131 Place131 Linked131 Catalogue131 Fourteen131
open Orbit131 (weight)
open scoped BigOperators
noncomputable section

def dim (f : Point → ℤ) (s : Finset Point) : ℕ :=
  if h : s.Nonempty then span s h f else 0

theorem dim_pos (s : Finset Point) (h : s.Nonempty) (f : Point → ℤ) : 0<dim f s := by
  obtain ⟨p,hp⟩ := h
  have ne : s.Nonempty := ⟨p,hp⟩
  have hl := below hp f
  have hh := above hp f
  simp only [dim,dif_pos ne,span,Int.lt_toNat]
  omega

theorem translated (k a b c : ℕ) :
    PowerSeries.coeff ℝ k (F per (BrickTable131.box a b c)) =
      ∑ s∈catalog k, Fourteen131.multiplicity (dim X s) (dim Y s) (dim Z s) a b c * weight k s := by
  rw [show BrickTable131.box a b c=brick a b c from rfl,finite_formula]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨h,_,_⟩ := mem_catalog.mp hs
  simp only [places,dif_pos h,count,Fourteen131.multiplicity,dim]

theorem value (k : ℕ) (hk : k≤14) : ∑ s∈catalog k,weight k s = 3*(defect k:ℝ) := by
  have bounds (s : Finset Point) (hs : s∈catalog k) (_ : weight k s≠0) :
      0<dim X s ∧ 0<dim Y s ∧ 0<dim Z s ∧ dim X s+dim Y s+dim Z s≤5 := by
    obtain ⟨h,_,hsize⟩ := mem_catalog.mp hs
    refine ⟨dim_pos s h X,dim_pos s h Y,dim_pos s h Z,?_⟩
    simp only [dim,dif_pos h]
    omega
  rw [←weighted _ (weight k) (dim X) (dim Y) (dim Z) bounds]
  rw [←congr_small (fun a b c _ _ _ _ => translated k a b c)]
  exact evaluate k hk

end
end CatalogValue131
