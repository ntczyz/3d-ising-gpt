import LowerDim131
import RodBranch131

namespace AxialSector131
open scoped BigOperators
open LowerDim131 CatalogValue131 Catalogue131 PowerSeries RodBranch131
open Place131 (Y Z)
noncomputable section

/-- Connected-support contributions confined to an x-parallel line, counted per site. -/
def sector : PowerSeries ℝ :=
  mk (fun k => ∑ s∈catalog k,if dim Y s=1 ∧ dim Z s=1 then Orbit131.weight k s else 0)

theorem resummed : sector=gain root := by
  ext k
  rw [sector,coeff_mk,←rods_all k k (by omega)]
  have h := physical_coeff k k (by omega)
  rw [map_sub] at h
  exact h

theorem closed_equations :
    constantCoeff ℝ root=1 ∧ root^2-(1+X^4)*root+(X^4-X^6)=0 ∧
    (root*(2*root-(1+X^4)))*sector=8*X^4*root-8*X^4+12*X^6 ∧
    constantCoeff ℝ (root*(2*root-(1+X^4)))=1 :=
  ⟨value_zero,quadratic,by rw [resummed]; exact algebraic_gain,gain_denominator_unit⟩

theorem scalar : constantCoeff ℝ sector=0 ∧ equation sector=0 ∧
    ∀ v : PowerSeries ℝ,constantCoeff ℝ v=0 → equation v=0 → v=sector := by
  rw [resummed]
  exact ⟨gain_zero,gain_equation,gain_unique⟩
end
end AxialSector131
