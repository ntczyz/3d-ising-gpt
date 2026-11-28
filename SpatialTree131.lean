import BrickTwenty131
import SmallBox131
import Orbit131

namespace SpatialTree131
open Sparse57 (Point)
open Place131 (brick X Y Z)
open scoped BigOperators

def cube := brick 2 2 2

def adjacent (p q : Point) : Prop :=
  (p.1-q.1).natAbs+(p.2.1-q.2.1).natAbs+(p.2.2-q.2.2).natAbs=1
instance (p q : Point) : Decidable (adjacent p q) := inferInstanceAs (Decidable (_ = (1:Nat)))

def degrees (s : Finset Point) : Multiset Nat :=
  s.val.map (fun p => (s.filter (adjacent p)).card)

def tripod (s : Finset Point) : Prop := degrees s=({1,1,1,3}:Multiset Nat)
def bent (s : Finset Point) : Prop := degrees s=({1,1,2,2}:Multiset Nat)
instance (s : Finset Point) : Decidable (tripod s) := inferInstanceAs (Decidable (_ = (_:Multiset Nat)))
instance (s : Finset Point) : Decidable (bent s) := inferInstanceAs (Decidable (_ = (_:Multiset Nat)))

def spatial (s : Finset Point) : Prop :=
  (s.image X).card=2 ∧ (s.image Y).card=2 ∧ (s.image Z).card=2
instance (s : Finset Point) : Decidable (spatial s) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Candidate support weights for all subsets of the eight vertices, including planar subsets. -/
def proposed (s : Finset Point) : ℤ :=
  let ds := degrees s
  if ds=({0}:Multiset Nat) then 12 else if ds=({1,1}:Multiset Nat) then 72
  else if ds=({1,1,2}:Multiset Nat) ∨ tripod s ∨ bent s then 36 else 0

def test (t : Finset Point) : Prop :=
  (SmallBox131.table t 18).getD 18 0=∑ a∈t.powerset,proposed a
instance (s : Finset Point) : Decidable (test s) := inferInstanceAs (Decidable ((_ : ℤ)=_))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem cube_table : ∀ t∈cube.powerset,test t := by native_decide

theorem support_eq (s : Finset Point) (sub : s⊆cube) :
    Orbit131.weight 18 s=(proposed s:ℝ) := by
  apply Connected131.zeta_unique (Orbit131.weight 18) (fun a => (proposed a:ℝ)) s
  intro t ht
  have bound := (SmallBox131.actual_table t 18 18 (by decide)).trans
    (congrArg (Int.cast (R:=ℝ)) (cube_table _ (Finset.mem_powerset.mpr (ht.trans sub))))
  rw [CubicSupport131.energy_coefficient (u:=cube) (ht.trans sub) 18,Int.cast_sum] at bound
  unfold Linked131.zeta
  exact (Finset.sum_congr rfl (fun a ha =>
    (Orbit131.ambient_weight ((Finset.mem_powerset.mp ha).trans (ht.trans sub)) 18).symm)).trans bound

def tripods := cube.powerset.filter tripod
def paths := cube.powerset.filter bent

set_option maxRecDepth 10000 in
theorem counts : tripods.card=8 ∧ paths.card=24 ∧ Disjoint tripods paths := by native_decide

def starAt (p : Point) := insert p (cube.filter (adjacent p))
def diagonalStarts := cube.filter (fun p => p.1=1)
def opposite (p : Point) : Point := (3-p.1,3-p.2.1,3-p.2.2)
def pathsAt (p : Point) : Finset (Finset Point) :=
  let middle := (cube ×ˢ cube).filter (fun e =>
    adjacent p e.1 ∧ adjacent e.1 e.2 ∧ adjacent e.2 (opposite p))
  middle.image (fun e => {p,e.1,e.2,opposite p})

set_option maxRecDepth 10000 in
theorem generators : tripods=cube.image starAt ∧ paths=diagonalStarts.biUnion pathsAt ∧
    cube.card=8 ∧ diagonalStarts.card=4 ∧ ∀ p∈diagonalStarts,(pathsAt p).card=6 := by native_decide

set_option maxRecDepth 10000 in
theorem classify : ∀ s∈cube.powerset,
    ((tripod s ∨ bent s) → spatial s ∧ s.card=4) ∧
      (spatial s → proposed s=if tripod s ∨ bent s then 36 else 0) := by native_decide

theorem spatial_weight (s : Finset Point) (sub : s⊆cube) (h : spatial s) :
    Orbit131.weight 18 s=if tripod s ∨ bent s then 36 else 0 := by
  rw [support_eq s sub,(classify s (Finset.mem_powerset.mpr sub)).2 h]
  split <;> norm_num

theorem spatial_sum : (∑ s∈cube.powerset.filter spatial, Orbit131.weight 18 s)=1152 := by
  have total : (∑ s∈cube.powerset.filter spatial,proposed s)=1152 := by native_decide
  rw [Finset.sum_congr rfl (g:=fun s => (proposed s:ℝ)) (fun s hs =>
    support_eq s (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1))]
  exact_mod_cast total

def stencil (f : Nat → Nat → Nat → ℝ) :=
  f 2 2 2-2*(f 1 2 2+f 2 1 2+f 2 2 1)+4*(f 2 1 1+f 1 2 1+f 1 1 2)-8*f 1 1 1

theorem physical_stencil : stencil (fun a b c => PowerSeries.coeff ℝ 18
    (Linked131.F CubicSupport131.per (brick a b c))) = 1152 := by
  have eqn (a b c : Nat) (ha : 0<a) (hb : 0<b) (hc : 0<c) (size : a+b+c≤6) :
      PowerSeries.coeff ℝ 18 (Linked131.F CubicSupport131.per (brick a b c)) =
        (BrickTwenty131.row20 a b c 18:ℝ) :=
    BrickTwenty131.verified a b c _ ha hb hc size (by decide)
  unfold stencil
  simp only [eqn 2 2 2 (by decide) (by decide) (by decide) (by decide),
    eqn 2 2 1 (by decide) (by decide) (by decide) (by decide),
    eqn 2 1 2 (by decide) (by decide) (by decide) (by decide),
    eqn 1 2 2 (by decide) (by decide) (by decide) (by decide),
    eqn 2 1 1 (by decide) (by decide) (by decide) (by decide),
    eqn 1 2 1 (by decide) (by decide) (by decide) (by decide),
    eqn 1 1 2 (by decide) (by decide) (by decide) (by decide),
    eqn 1 1 1 (by decide) (by decide) (by decide) (by decide)]
  norm_num [BrickTwenty131.row20,BrickTwenty131.higher,BrickTable131.bondCount]

end SpatialTree131
