import Collective39

namespace Six41
abbrev PairFn := Nat → Nat → Rat
def pfAux (a : PairFn) : Nat → List Nat → Rat
  | _, [] => 1
  | 0, _::_ => 0
  | n+1, i::xs => ((xs.zip (List.range xs.length)).map fun (j,k) =>
      (if k%2=0 then 1 else -1)*a i j*pfAux a n (xs.eraseIdx k)).sum
def pf (a : PairFn) := pfAux a 3
def sites := List.range 6
def subset (m : Nat) := sites.filter (fun i => m.testBit i)
def dual (c : List Nat → Rat) (i j : Nat) : Rat :=
  (if (i+j+1)%2=0 then 1 else -1)*c (sites.filter (fun k => k != i && k != j))
def raw (p q : Nat) :=
  let step := fun (v : Array Nat) =>
    let ids := Array.range 512
    let h := Collective39.floorEdges.foldl (fun (a : Array Nat) e =>
      ids.map fun i => q*a[i]!+p*a[i ^^^ e]!) v
    ids.map fun i => h[i]! * p^(Collective39.pop i) * q^(9-Collective39.pop i)
  step (step ((Array.mkArray 512 0).set! 0 1))
def order := #[0,1,2,5,4,3]
def cert (p q : Nat) (allPositive : Bool) : Bool := Id.run do
  let v := raw p q
  let m := fun (s : List Nat) => (v[(s.map fun i => 2^order[i]!).sum]! : Rat) / v[0]!
  let a : PairFn := fun i j => m [i,j]
  let b := dual (fun s => m s - pf a s)
  let h := pf b sites
  let r := m sites - pf a sites - (sites.map fun i =>
    ((sites.filter (fun j => i<j)).map fun j => a i j * b i j).sum).sum
  let d := dual (pf b)
  let sumRoots := r/h
  let prodRoots := -1/h
  let checkMask := fun (mask : Nat) => Id.run do
    let g : Rat → Rat := fun (x : Rat) => ((List.range 64).filterMap fun s =>
      let l := subset s
      if l.length%2=0 then some ((if (Collective39.pop (mask &&& s))%2=0 then 1 else -1)*
          pf (fun i j => a i j+x*d i j) l) else none).sum
    let c0 := g 0
    let v1 := g 1
    let vm := g (-1)
    let c2 := (v1+vm)/2-c0
    let c3 := ((g 2-c0-4*c2)/2-(v1-vm)/2)/3
    let c1 := (v1-vm)/2-c3
    let lo := c0-c2*prodRoots-c3*sumRoots*prodRoots
    let hi := c1+c2*sumRoots+c3*(sumRoots^2-prodRoots)
    let prod : Rat := lo^2+lo*hi*sumRoots+hi^2*prodRoots
    return if allPositive then decide (0<prod ∧ 0<2*lo+hi*sumRoots) else decide (prod<0)
  return decide (0<h ∧ 0<r) && (if allPositive then (List.range 64).all checkMask else checkMask 7)

set_option maxRecDepth 10000 in
theorem near_critical : cert 7 32 false=true := by native_decide
set_option maxRecDepth 10000 in
theorem positive_example : cert 1 2 true=true := by native_decide
end Six41
