import AnimalSize131
import RodTransfer131

namespace MinVolume131
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131 AnimalSize131 Place131
noncomputable section

/-- A new adjacent site shares at least the edge to its occupied neighbour. -/
theorem shared {s : Finset Point} {p q : Point}
    (hp : p∈s) (fresh : q∉s) (adj : Adj p q) :
    1≤(boundary s∩boundary {q}).card := by
  obtain ⟨e,way⟩ := adj
  have neq : p≠q := fun h => fresh (h ▸ hp)
  apply Finset.card_pos.mpr
  refine ⟨e,?_⟩
  rw [Finset.mem_inter,mem_boundary,mem_boundary]
  rcases way with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [h1,h2,hp,fresh,neq]

theorem perimeter_upper {s : Finset Point} (g : Grow s) : per s≤4*s.card+2 := by
  induction g with
  | one p => rw [RodTransfer131.single_per]; simp
  | @add s _ p q hp adj ih =>
    by_cases h : q∈s
    · simpa only [Finset.insert_eq_of_mem h] using ih
    · have upper := RodTransfer131.toggling h
      rw [RodTransfer131.single_per] at upper
      have edge := shared hp h adj
      rw [Finset.card_insert_of_not_mem h]
      omega

def spanSum (s : Finset Point) (h : s.Nonempty) := span s h X+span s h Y+span s h Z

theorem perimeter_lower {s : Finset Point} (g : Grow s) :
    4*spanSum s (inhabited g)≤per s+6 := by
  have h := layer_bound s g
  rw [layer_card s g 0,layer_card s g 1,layer_card s g 2] at h
  exact h

theorem span_positive {s : Finset Point} (h : s.Nonempty) (f : Point → ℤ) :
    1≤span s h f := by
  obtain ⟨p,hp⟩ := h
  have l := below hp f
  have r := above hp f
  change 0<(hi s _ f-lo s _ f+1).toNat
  rw [Int.lt_toNat]
  omega

theorem sum_ge_three {s : Finset Point} (h : s.Nonempty) : 3≤spanSum s h := by
  have x := span_positive h X
  have y := span_positive h Y
  have z := span_positive h Z
  unfold spanSum
  omega

theorem volume_lower {s : Finset Point} (g : Grow s) : spanSum s (inhabited g)-2≤s.card := by
  have l := perimeter_lower g
  have u := perimeter_upper g
  omega

theorem minimum_perimeter {s : Finset Point} (g : Grow s)
    (minimum : s.card=spanSum s (inhabited g)-2) :
    per s=4*spanSum s (inhabited g)-6 := by
  have l := perimeter_lower g
  have u := perimeter_upper g
  have positive := sum_ge_three (inhabited g)
  omega

end
end MinVolume131
