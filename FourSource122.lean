import Mathlib.Analysis.SpecificLimits.Normed
namespace FourSource122
open Finset BigOperators

-- A component containing the marked site i has even total terminal count.
-- The other three Booleans record membership of j,k,l. Repetitions allowed.
theorem partner (j k l : Bool)
    (h : Even (1+j.toNat+k.toNat+l.toNat)) : j=true ∨ k=true ∨ l=true := by
  cases j <;> cases k <;> cases l <;> simp_all

-- Two-colour switching injection, allowing all three target pairings to overlap:
-- different witnesses are sent to disjoint tagged copies.
theorem tagged_bound {X Y : Type*} [DecidableEq Y]
    (s : Finset X) (t : Finset Y) (f : X → Y)
    (hs : Set.InjOn f s) (ht : ∀ i∈s,f i∈t) (u : X → ℝ) (v : Y → ℝ)
    (pos : ∀ j∈t,0≤v j) (pres : ∀ i∈s,u i=v (f i)) :
    (∑ i∈s,u i)≤ ∑ j∈t,v j := by
  calc
    _ = ∑ i∈s,v (f i) := sum_congr rfl pres
    _ = ∑ j∈s.image f,v j := (sum_image hs).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun j hj => by obtain ⟨i,hi,rfl⟩ := mem_image.mp hj; exact ht i hi)
      (fun j hj _ => pos j hj)

end FourSource122
