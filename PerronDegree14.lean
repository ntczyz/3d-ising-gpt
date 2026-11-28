import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace PerronDegree14
abbrev M := Array (Array Nat)

def tab {α : Type} (n : Nat) (f : Nat → α) := ((List.range n).map f).toArray
def mm (p : Nat) (x y : M) : M := tab x.size fun i => tab y[0]!.size fun j =>
  ((List.range y.size).foldl (fun a k => a+((x[i]!)[k]!)*((y[k]!)[j]!)) 0)%p
def eye (n : Nat) : M := tab n fun i => tab n fun j => if i=j then 1 else 0
def masks (n : Nat) := ((List.range (2^n)).filter fun s =>
  ((List.range n).filter s.testBit).length%2==0).toArray
def lay (p : Nat) (l r : Nat) (es : List (Nat × Nat)) : M := Id.run do
  let size := 2^(l+r)
  let mut v := (Array.mkArray size 0).set! 0 1
  for (i,j) in es do
    let b := 2^i+2^(l+j)
    v := tab size fun k => (41*v[k]!+9*v[k ^^^ b]!)%p
  return (masks l).map fun a => (masks r).map fun b => v[a+b*2^l]!
def product (p : Nat) (ls : List M) := ls.foldl (mm p) (eye 16)
def s0 (p : Nat) := lay p 5 7 [(0,0),(0,1),(0,2),(1,1),(1,3),(2,3),(2,6),(3,3),(3,4),(4,5),(4,6)]
def s1 (p : Nat) := lay p 7 5 [(0,0),(1,0),(1,1),(2,3),(3,1),(3,2),(3,4),(4,2),(5,3),(6,3),(6,4)]
def s2 (p : Nat) := lay p 5 7 [(0,0),(0,1),(1,1),(1,4),(2,2),(2,3),(2,5),(3,4),(3,6),(4,4),(4,5)]
def s3 (p : Nat) := lay p 7 5 [(0,0),(1,0),(1,1),(2,0),(3,3),(4,1),(4,2),(4,4),(5,2),(5,3),(6,4)]
def s4 (p : Nat) := lay p 5 7 [(0,0),(0,1),(1,1),(1,3),(2,1),(2,2),(3,2),(3,5),(4,3),(4,4),(4,6)]
def s5 (p : Nat) := lay p 7 5 [(0,0),(1,0),(1,1),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(5,3),(6,4)]
def s6 (p : Nat) := lay p 7 7 [(0,0),(1,0),(1,2),(2,0),(3,1),(3,4),(4,2),(4,3),(4,5),(5,3),(5,4),(5,6),(6,5)]
def s7 (p : Nat) := lay p 7 7 [(0,0),(0,1),(0,2),(1,1),(1,3),(2,5),(3,3),(3,6),(4,3),(4,4),(5,5),(5,6),(6,6)]
def s8 (p : Nat) := lay p 7 7 [(0,0),(0,2),(1,0),(1,1),(1,3),(2,5),(3,3),(3,4),(3,6),(4,4),(5,5),(6,5),(6,6)]
def s9 (p : Nat) := lay p 7 7 [(0,0),(0,1),(1,2),(2,1),(2,3),(3,1),(3,2),(4,2),(4,5),(5,3),(5,4),(5,6),(6,5)]
def s10 (p : Nat) := lay p 7 7 [(0,0),(1,0),(1,1),(1,3),(2,1),(2,4),(3,2),(3,3),(3,5),(4,4),(5,4),(6,5),(6,6)]
def s11 (p : Nat) := lay p 7 7 [(0,0),(0,1),(1,0),(2,1),(3,1),(3,4),(4,2),(4,3),(4,5),(5,4),(5,6),(6,4),(6,5)]
def A (p : Nat) := product p [s0 p,s1 p,s2 p,s3 p,s4 p,s5 p,s0 p,s1 p,s2 p,s3 p,s4 p,s5 p]
def B (p : Nat) := product p [s0 p,s1 p,s2 p,s6 p,s7 p,s8 p,s9 p,s10 p,s11 p,s3 p,s4 p,s5 p]
-- The elimination produces a candidate only; the theorem checks its product.
def candidate (p : Nat) (x : M) : M := Id.run do
  let mut a := x
  let mut b := eye 16
  for j in [:16] do
    let piv := ((List.range 16).find? fun i => j≤i && (a[i]!)[j]! != 0).getD j
    a := (a.set! j a[piv]!).set! piv a[j]!
    b := (b.set! j b[piv]!).set! piv b[j]!
    let z := ((a[j]!)[j]!)^(p-2) % p
    let ar := a[j]!.map fun h => h*z%p
    let br := b[j]!.map fun h => h*z%p
    a := a.set! j ar; b := b.set! j br
    for i in [:16] do
      if i != j then
        let v := (a[i]!)[j]!
        a := a.set! i (tab 16 fun k => ((a[i]!)[k]!+(p-v)*ar[k]!)%p)
        b := b.set! i (tab 16 fun k => ((b[i]!)[k]!+(p-v)*br[k]!)%p)
  return b
def frob (p n : Nat) (m : M) : M := Id.run do
  let mut z := m
  for _ in [:n] do
    let mut acc := eye 16
    let mut power := z
    for b in [:8] do
      if p.testBit b then acc := mm p acc power
      power := mm p power power
    z := acc
  return z
def criterion (p : Nat) (m : M) : Bool := Id.run do
  let t := frob p 8 m
  let diff := tab 16 fun i => tab 16 fun j =>
    ((t[i]!)[j]! + p - (m[i]!)[j]!)%p
  return frob p 8 t == m && mm p diff (candidate p diff) == eye 16
theorem primeA : Nat.Prime 127 := by decide
theorem primeB : Nat.Prime 149 := by decide
theorem frobenius_certificates : criterion 127 (A 127)=true ∧ criterion 149 (B 149)=true := by
  native_decide

-- Independent checks that row operations produce the stated rank: L and
-- its inverse multiply to I, L X=R, and R has the displayed unit columns
-- and all-zero bottom rows. Thus even a faulty pivot search cannot certify
-- a false rank.
def rankOK (p wanted : Nat) (x : M) : Bool := Id.run do
  let mut a := x
  let mut b := eye 16
  let mut pivots : Array Nat := #[]
  for j in [:16] do
    let r := pivots.size
    match (List.range 16).find? (fun i => r≤i && (a[i]!)[j]! != 0) with
    | none => continue
    | some piv =>
      a := (a.set! r a[piv]!).set! piv a[r]!
      b := (b.set! r b[piv]!).set! piv b[r]!
      let z := ((a[r]!)[j]!)^(p-2) % p
      let ar := a[r]!.map fun h => h*z%p
      let br := b[r]!.map fun h => h*z%p
      a := a.set! r ar; b := b.set! r br
      for i in [:16] do
        if i != r then
          let v := (a[i]!)[j]!
          a := a.set! i (tab 16 fun k => ((a[i]!)[k]!+(p-v)*ar[k]!)%p)
          b := b.set! i (tab 16 fun k => ((b[i]!)[k]!+(p-v)*br[k]!)%p)
      pivots := pivots.push j
  let stripes := (List.range 16).all fun i => (List.range wanted).all fun r =>
    (a[i]!)[pivots[r]!]! == (if i=r then 1 else 0)
  let zeroRows := (List.range 16).all fun i => i < wanted || (a[i]!).all (· == 0)
  return pivots.size==wanted && mm p b x==a && mm p b (candidate p b)==eye 16 &&
    stripes && zeroRows
def fixedCheck (p d nullity : Nat) (m : M) : Bool := Id.run do
  let t := frob p d m
  let diff := tab 16 fun i => tab 16 fun j => ((t[i]!)[j]! + p - (m[i]!)[j]!)%p
  return rankOK p (16-nullity) diff
theorem prime109 : Nat.Prime 109 := by decide
theorem prime173 : Nat.Prime 173 := by decide
theorem splitA : ([ (1,0),(2,2),(3,3),(11,11) ].all fun (d,k) =>
    fixedCheck 109 d k (A 109)) = true := by native_decide
theorem splitB : ([ (1,1),(2,3),(13,14) ].all fun (d,k) =>
    fixedCheck 173 d k (B 173)) = true := by native_decide
end PerronDegree14
