import Gate165Cube
open Finset Classical Gate165
open scoped BigOperators
noncomputable section
namespace Vacuum165
variable {I : Type} [Fintype I] [LinearOrder I]

def shift (r x : State I) : State I := fun i => xor (r i) (x i)
def base (f : Tensor I) (r : State I) : Tensor I := fun x => f (shift r x)

theorem shift_turn (r x : State I) (i : I) :
    shift r (turn i x) = turn i (shift r x) := by
  funext j
  by_cases h : j=i
  · subst j; cases a : r i <;> cases b : x i <;> simp [shift,turn,a,b]
  · simp [shift,turn,h]

theorem shift_phase (r x y : State I) (i : I) :
    phase i (shift r x) (shift r y) = phase i x y := by
  rw [phase,phase,sign,sign,sign,sign,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  unfold shift
  cases r j <;> cases x j <;> cases y j <;> norm_num [spin]

theorem shift_ok {f : Tensor I} (h : matchgate f) (r : State I) :
    matchgate (base f r) := by
  intro x y
  rw [←h (shift r x) (shift r y)]
  apply sum_congr rfl
  intro i _
  have e : shift r x i=shift r y i ↔ x i=y i := by
    unfold shift; cases r i <;> cases x i <;> cases y i <;> decide
  simp only [term,base,e,shift_turn,shift_phase]

theorem rebase_wick {f : Tensor I} (h : matchgate f) (r x : State I) (i : I)
    (g : x i=true) (l : ∀ j,j<i → x j=false) :
    f r * f (shift r x) =
      -∑ j ∈ (occupied x).erase i,sign (pre j) x * f (jump j i r) *
        f (jump j i (shift r x)) := by
  have z : shift r (nilState I)=r := by funext j; simp [shift,nilState]
  simpa only [base,jump,shift_turn,z] using wick (shift_ok h r) x i g l

theorem physical_rebase (s t : ℝ) (r : State Port) :
    matchgate (base (extension s t) r) := shift_ok (extended s t) r

#print axioms shift_ok
#print axioms rebase_wick
#print axioms physical_rebase
end Vacuum165
