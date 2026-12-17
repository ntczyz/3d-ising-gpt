import AdjacentStars135
import Balance220
set_option autoImplicit false
namespace Lattice220
open Finset
open AdjacentStars135 (Site)

def directions : Finset Site := (AdjacentStars135.next 0).toFinset

theorem reversed : ∀d∈directions,-d∈directions := by decide

set_option maxHeartbeats 1800000 in
theorem twoSteps : ∀a∈directions,∀b∈directions,∀c∈directions,∀d∈directions,
    a+b=c+d→a+b≠0→a=c∨a=d := by decide

def ports (U : Finset Site) (p : Site) := directions.filter (fun d=>p+d∈U)
def neighbours (U : Finset Site) (p : Site) :=
  (directions \ ports U p).image (fun d=>p+d)

theorem cardOutside (U : Finset Site) (p : Site) :
    (neighbours U p).card+(ports U p).card=6 := by
  have h : ports U p ⊆ directions := filter_subset _ _
  have a : directions.card=6 := by decide
  rw [neighbours,card_image_of_injective _ (fun _ _ e=>add_left_cancel e),
    card_sdiff h,Nat.sub_add_cancel (card_le_card h),a]

def turn (U : Finset Site) (p : Site) (J : Finset Site) : Prop :=
  ∀a∈directions,∀b∈directions,a+b≠0→p+(a+b)∈U→
    ∃c∈ports U p,∃d∈ports U p ∪ J,a+b=c+d

def shared (U : Finset Site) : Finset Site :=
  U.biUnion (fun p=> (neighbours U p).filter (fun w=>∃q∈U,q≠p∧w∈neighbours U q))

#print axioms reversed
#print axioms twoSteps
#print axioms cardOutside
end Lattice220
