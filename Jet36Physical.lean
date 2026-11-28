import GraphRead36
import Jet36Families
import LocalPhysical35

namespace Jet36Physical
open Lean Elab Term JetLabels35
open GraphRead36 (G)
elab "cut36labels%" : term => do
  let base := (System.FilePath.mk (← Lean.MonadLog.getFileName)).parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (base / "Jet36Labels.dat"))
def labels : Array (Array (Nat × Nat)) :=
 ((cut36labels%.trim.splitOn "\n").map fun line => ((line.splitOn " ").map fun p =>
    match p.splitOn "," with
    | [a,b] => (a.toNat!,b.toNat!)
    | _ => panic! "invalid cut label").toArray).toArray
def enc : Colour → Nat
 | [] => 0
 | (c,u,d)::xs => c+4*u+32*(d+8).toNat+1024*enc xs
def dec (v : Nat) : Nat → Colour
 | 0 => []
 | n+1 => (v%4,v/4%8,(v/32%32 : Int)-8)::dec (v/1024) n
abbrev Moves := List ((Nat × Nat) × Int)
def getMoves (spec : Spec) (v : Nat) : Moves :=
  (LocalPhysical35.collect (LocalPhysical35.signed spec (dec v (1+spec.2.length)))).map
    fun ((u,ss),c) => ((u,enc ss),c)
def legal (spec : Spec) (v : Nat) : Bool :=
 let s:=dec v (1+spec.2.length)
 enc s==v && s.head!.2.2==0 && s.head!.2.1≤spec.1 &&
 (s.tail!.zip spec.2).all fun ((cut,used,delta),(h,goal)) =>
   used≤h && delta.natAbs ≤ 2*used && (goal-delta).natAbs ≤ LocalPhysical35.two cut + 2*(h-used)
-- Every nonzero successor has exactly one decoded physical colour state.
def reversible (spec : Spec) (label : Nat) : Bool :=
  (LocalPhysical35.collect (LocalPhysical35.signed spec (dec label (1+spec.2.length)))).all
    fun ((_,st),_) => dec (enc st) (1+spec.2.length) == st
abbrev Table := Lean.HashMap (Nat × Nat) Nat
def actual (index : Table) (red blue : Moves) : Option (List Nat) := Id.run do
  let mut sums : Lean.HashMap Nat Int := {}
  for ((u,r),x) in red do
    for ((v,s),y) in blue do
      if u==v then
        let some j:= index.find? (r,s) | return none
        let key:=j*3+LocalPhysical35.two u
        sums:=sums.insert key ((sums.find? key).getD 0+x*y)
  let mut rs : List Nat := []
  for (k,c) in sums.toList do
    if c != 0 then
      if c.natAbs≥256 then return none
      rs:=((k*256+c.natAbs)*2+(if c<0 then 1 else 0))::rs
  return some (rs.mergeSort (·≤·))

def check (g : G) (ls : Array (Nat × Nat)) (sp : Int × Int × Jet36Data.Spec × Jet36Data.Spec) : Bool := Id.run do
  let (f,d,a,b):=sp
  if g.factor != f || g.offset != d || ls.size != g.rows.size || g.target≥ls.size then return false
  if ls[0]! != (enc (LocalPhysical35.start a),enc (LocalPhysical35.start b)) ||
      ls[g.target]! != (enc (LocalPhysical35.target a),enc (LocalPhysical35.target b)) then return false
  let mut index : Table := {}
  let mut ca : Lean.HashMap Nat Moves := {}
  let mut cb : Lean.HashMap Nat Moves := {}
  for i in List.range ls.size do
    let (r,s):=ls[i]!
    if index.contains (r,s) then return false
    index:=index.insert (r,s) i
    if !(ca.contains r) then
      if !(legal a r && reversible a r) then return false
      ca:=ca.insert r (getMoves a r)
    if !(cb.contains s) then
      if !(legal b s && reversible b s) then return false
      cb:=cb.insert s (getMoves b s)
  for i in List.range ls.size do
    let (r,s):=ls[i]!
    let row:=g.rows[i]!
    let target:=row.codes.toList.mergeSort (·≤·)
    if actual index ((ca.find? r).getD []) ((cb.find? s).getD []) != some target then return false
  return true
def audit : Bool := Id.run do
  let gs:=GraphRead36.graphs
  let ls:=labels
  let ss:=Jet36Data.terms.toArray
  if gs.size != 148 || ls.size != 148 || ss.size != 148 then return false
  for i in List.range gs.size do
    if !(check gs[i]! ls[i]! ss[i]!) then return false
  return true
theorem physical_successors : audit=true := by native_decide
end Jet36Physical


