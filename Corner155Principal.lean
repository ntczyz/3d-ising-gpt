import Corner155End
import Bridge155Combine
open Finset Mirror150 Bridge155 Tile148 Pauli149 Contact154
open scoped Matrix BigOperators
noncomputable section
namespace Corner155
variable {I : Type*} [Fintype I] [DecidableEq I] {t α : ℝ} {H : ℕ}
local notation "U" => Config I

/-- The end of each word selects the corresponding slice of the *same*
    positive eigenvector of the homogeneous enlarged slab. -/
theorem principal_basis (ht : 0<t) (lt : t<1) (F : Finset (I×I))
    {h : Line U (H+2) → ℝ} (p : Words155.PF (plane t F) (V t) (H+2) h α) :
    LastFree (Channel154.attach t F (slab H F) (face H)) (readEnd h) H := by
  let s : U := fun _ => false
  exact to_last_free ht lt F F h (weighted_full ht lt F s h (end_full ht lt F p s))

def rate (I : Type*) [Fintype I] (H : ℕ) (α : ℝ) := ((2:ℝ)^Fintype.card I)^(H+1) * α

theorem principal_lower (ht : 0<t) (lt : t<1) (F : Finset (I×I))
    {h : Line U (H+2) → ℝ} (p : Words155.PF (plane t F) (V t) (H+2) h α)
    (S : Finset U) (o : U) (c : U → List U → ℝ) :
    let A := Channel154.attach t F (slab H F) (face H)
    let β := rate I H α
    β^(H+1) • readEnd h o =
      (∑ s ∈ S,∑ d ∈ range H,Channel154.poly A (c s) (d+1) *ᵥ
        (β^(H-d) • readEnd h s)) →
      2^Fintype.card I ≤ 2*S.card :=
  half_eigen ht lt (principal_basis ht lt F p) (main_eigen p) S o c

#print axioms principal_basis
#print axioms principal_lower
end Corner155
