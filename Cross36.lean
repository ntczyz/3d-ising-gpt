import CrossInv36
import Bands34
namespace Cross36
def keys := (List.range 8).bind fun a => (List.range 8).filterMap fun b =>
  let bits := fun k : Nat => ((List.range 3).filter fun i => k.testBit i).length
  if bits a%2=bits b%2 then some (a,b) else none
def opts (cut : Nat) := (List.range 8).bind fun right => (List.range 4).filterMap fun r =>
  let rung := fun i : Nat => if i<2 ∧ r.testBit i then 1 else 0
  let deg := fun i : Nat => (cut.testBit i).toNat+(right.testBit i).toNat+
    rung i+(if i=0 then 0 else rung (i-1))
  if (List.range 3).all (fun i => deg i≤1) then
    let mask:=deg 0+2*deg 1+4*deg 2
    let num:=((List.range 3).filter fun i => right.testBit i).length+
      ((List.range 2).filter fun i => r.testBit i).length
    some (right,mask,(-1:Int)^num)
  else none
def cutrow (a b : Nat) := (opts a).bind fun (u,m,s) =>
  (opts b).filterMap fun (v,n,t) => if m=n then some ((u,v),s*t) else none
def matrix := keys.toArray.map fun p => keys.toArray.map fun q =>
  (if p=q then (1:Int) else 0)-((cutrow p.1 p.2).map fun (r,c) => if r=q then c else 0).sum
def check := Id.run do
  let m:=matrix
  let b:=CrossInv36.witness
  return keys.length==32 && (List.range 32).all fun i => (List.range 32).all fun j =>
    ((List.range 32).map (fun k => (b[i]!)[k]! * (m[k]!)[j]!)).sum == (if i=j then 12 else 0)
theorem left_inverse : check=true := by native_decide
end Cross36
