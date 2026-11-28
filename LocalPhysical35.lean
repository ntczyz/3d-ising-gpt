import JetGraphs35
import JetLabels35
import Mathlib.Data.Real.Basic
namespace LocalPhysical35
open JetLabels35 JetGraphs35
abbrev Line := Nat × Nat × Int
-- Every new edge choice is a triple: the rung, the upper outgoing horizontal,
-- and the lower outgoing horizontal. Incoming horizontal edges were charged
-- once in the preceding column.
structure Event where
  out : Nat
  mask : Nat
  excess : Nat
  fresh : Nat
  deriving Inhabited
def two (n : Nat) := n%2+(n/2)%2
def localEdges (incoming : Nat) (r x y : Bool) : Event :=
  let up := incoming%2+r.toNat+x.toNat
  let down := (incoming/2)%2+r.toNat+y.toNat
  ⟨x.toNat+2*y.toNat, up%2+2*(down%2),up/2+down/2,r.toNat+x.toNat+y.toNat⟩
def choices (incoming : Nat) := [true,false].bind fun r =>
  [true,false].bind fun x => [true,false].map fun y => localEdges incoming r x y
def jump (u e : Nat) : Int := (two (u ^^^ e) : Int) - two u
-- Any future cut contributes at most its pending stubs plus two endpoints per
-- remaining edge. The outgoing-stub term telescopes between columns.
theorem column_budget : ∀ i u : Fin 4, ∀ r x y : Bool,
    let e:=localEdges i r x y
    (jump u e.mask).natAbs + two e.out ≤ two i + 2*e.fresh := by native_decide
theorem degree_balance : ∀ i : Fin 4, ∀ r x y : Bool,
    let e:=localEdges i r x y
    two i+2*e.fresh=two e.out+two e.mask+2*e.excess := by native_decide
inductive Tail : Nat → Nat → Int → Prop where
  | stop : Tail 0 0 0
  | add {i o b e : Nat} {x d : Int} : x.natAbs + o ≤ i + 2*e →
      Tail o b d → Tail i (b+e) (x+d)
theorem sound_budget {i b : Nat} {d : Int} (h : Tail i b d) : d.natAbs ≤ i+2*b := by
  induction h with
  | stop => decide
  | @add i o b e x d h _ ih =>
    have := Int.natAbs_add_le x d
    omega
def sparse (parts : List ((Nat × Int) × Line)) (mask : Nat) : List (Nat × Colour) :=
  match parts with
  | [] => [(mask,[])]
  | ((budget,goal),(incoming,used,delta))::xs =>
    (choices incoming).bind fun e =>
      let used' := used+e.fresh
      let delta' := delta+jump mask e.mask
      if used'≤budget && (goal-delta').natAbs ≤ two e.out+2*(budget-used') then
        (sparse xs (mask ^^^ e.mask)).map fun (u,c) => (u, (e.out,used',delta')::c)
      else []
def signed (spec : Spec) (s : Colour) : List ((Nat × Colour) × Int) :=
  match s with
  | [] => []
  | (cut,spent,_)::ss =>
    (choices cut).bind fun e =>
      if e.excess+spent>spec.1 then []
      else (sparse (spec.2.zip ss) e.mask).map fun (u,c) =>
        ((u,(e.out,e.excess+spent,0)::c), if e.fresh%2=0 then 1 else -1)
def bump {α : Type} [BEq α] (k : α) (n : Int) : List (α × Int) → List (α × Int)
  | [] => [(k,n)]
  | (j,c)::rest => if k==j then (j,c+n)::rest else (j,c)::bump k n rest
def collect {α : Type} [BEq α] (xs : List (α × Int)) :=
  (xs.foldl (fun s (k,c) => bump k c s) []).filter (fun (_,c) => c != 0)
def start (s : Spec) : Colour := (0,0,0)::s.2.map (fun _ => (0,0,0))
def target (s : Spec) : Colour := (0,s.1,0)::s.2.map (fun (n,d) => (0,n,d))
def checkRow (labels : Labels) (s : Colour × Colour) (row : List Edge) : Bool := Id.run do
  let red := collect (signed labels.specA s.1)
  let blue := collect (signed labels.specB s.2)
  let mut actual : List ((Nat × Nat) × Int) := []
  for ((u,r),a) in red do
    for ((v,b),d) in blue do
      if u==v then
        let j:=labels.states.toList.indexOf (r,b)
        if j≥labels.states.size then return false
        actual := bump (j,two u) (a*d) actual
  let net:=actual.filter (fun (_,c) => c != 0)
  let expect:=row.map fun (i,h,c) => ((i,h),c)
  return net.length==expect.length && expect.eraseDups.length==expect.length &&
    net.all (fun t => expect.contains t)
def check (L : Labels) (g : Graph) :=
  L.states.size==g.rows.size && g.accepting<L.states.size &&
  L.states.toList.eraseDups.length==L.states.size &&
  L.states[0]! == (start L.specA,start L.specB) &&
  L.states[g.accepting]! == (target L.specA,target L.specB) &&
  (List.range L.states.size).all (fun i => checkRow L L.states[i]! g.rows[i]!)
theorem physical_tables : (all.zip graphs).length=10 ∧
    (all.zip graphs).all (fun (l,g) => check l g)=true := by native_decide
def spec0 : Spec := (0,[])
def spec1 : Spec := (1,[])
def one0 : Spec := (0,[(1,0)])
def formula : List (Spec × Spec × Int) :=
  [(spec1,spec1,1),(one0,spec1,2),(one0,one0,1),
   (spec0,(2,[]),2),(spec0,(0,[(1,2)]),-2),(spec0,(0,[(1,-2)]),2),
   (spec0,(1,[(1,0)]),2),(spec0,(0,[(1,0),(1,0)]),2),
   (spec0,(0,[(2,0)]),-2),(spec0,(0,[(1,2),(1,-2)]),2)]
theorem checked_factors : (all.zip graphs).map (fun (l,g) => (l.specA,l.specB,g.factor)) =
    formula := by native_decide
end LocalPhysical35



