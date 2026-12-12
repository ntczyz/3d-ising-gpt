import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
noncomputable section
namespace Fold154

/-- Sum over the auxiliary edge's two values at fixed current parities. -/
def edge (t : ℝ) (x y o : Bool) :=
  (if x then t else 1) * (if y then t else 1) *
    (if x || y then if o then 1 else 0 else if o then t^2 else 1-t^2)

theorem open_switch (t : ℝ) (x y : Bool) :
    edge t (!x) (!y) true=edge t x y true := by
  cases x <;> cases y <;> simp [edge] <;> ring

theorem closed_switch (t : ℝ) (x y : Bool) :
    edge t x y false=if x || y then 0 else 1-t^2 := by
  cases x <;> cases y <;> simp [edge]

/-- Force the edge open and toggle the second current only.
The total incoming mass divided by the outgoing mass costs at most 1/t. -/
theorem force_one {t : ℝ} (p : 0<t) (q : t≤1) (x y : Bool) :
    t*(edge t x y true+edge t x y false) ≤ edge t x (!y) true := by
  have h : t^2≤1 := by nlinarith
  cases x <;> cases y <;> simp [edge] <;> nlinarith only [p,h,mul_le_mul_of_nonneg_left h p.le]

variable {I : Type*} [DecidableEq I]
local notation "S" => Finset I

def flip (x y : S) := (x\y) ∪ (y\x)

theorem twice (x : S) : Function.Involutive (flip x) := by
  intro y
  ext i
  by_cases hx : i∈x <;> by_cases hy : i∈y <;> simp [flip,hx,hy]

def state (o : S) (i : I) := decide (i∈o)

theorem state_flip {i : I} {P : S} (o : S) (hi : i∈P) :
    state (flip P o) i = !(state o i) := by
  by_cases e : i∈o <;> simp [state,flip,e,hi]

theorem state_fix {i : I} {P : S} (o : S) (hi : i∉P) :
    state (flip P o) i = state o i := by
  by_cases e : i∈o <;> simp [state,flip,e,hi]

def wt (t : ℝ) (x y F o : S) :=
  ∏ i∈F,edge t (state x i) (state y i) (state o i)

theorem open_path (t : ℝ) (x y F P o : S) (h : P⊆o) :
    wt t (flip P x) (flip P y) F o=wt t x y F o := by
  apply prod_congr rfl
  intro i _
  by_cases e : i∈P
  · rw [state_flip _ e,state_flip _ e,show state o i=true by simp [state,h e]]
    exact open_switch _ _ _
  rw [state_fix _ e,state_fix _ e]

theorem edge_pos {t : ℝ} (p : 0<t) (q : t≤1) (x y o : Bool) : 0≤edge t x y o := by
  cases x <;> cases y <;> cases o <;> simp [edge,abs_of_pos p] <;> first | exact q | positivity

theorem wt_pos {t : ℝ} (p : 0<t) (q : t≤1) (x y F o : S) : 0≤wt t x y F o :=
  prod_nonneg (fun _ _ => edge_pos p q _ _ _)

theorem wt_insert (t : ℝ) (x y F o : S) {i : I} (hi : i∉F) :
    wt t x y (insert i F) o=edge t (state x i) (state y i) (state o i)*wt t x y F o :=
  prod_insert hi

theorem wt_ignore (t : ℝ) (x y F o : S) {i : I} (hi : i∉F) :
    wt t x y F (insert i o)=wt t x y F o := by
  apply prod_congr rfl
  intro j hj
  have e : j≠i := fun h => hi (h ▸ hj)
  simp [state,e]

theorem marginal {s : S} {i : I} (hi : i∉s) (f : S → ℝ) :
    (∑ x ∈ (insert i s).powerset, f x) =
    ∑ x ∈ s.powerset, (f x+f (insert i x)) := by
  have absent (x : S) (hx : x∈s.powerset) : i∉x :=
    fun h => hi (mem_powerset.mp hx h)
  have d : Disjoint s.powerset (s.powerset.image (insert i)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact absent _ hx (mem_insert_self ..)
  rw [powerset_insert,sum_union d,sum_image,sum_add_distrib]
  intro x hx y hy e
  have u := congrArg (fun a : S => a.erase i) e
  simpa [absent x hx,absent y hy] using u

#print axioms open_path
#print axioms force_one
end Fold154
