import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace WingPack16
abbrev P := Array Int
def tab {α} (n : Nat) (f : Nat → α) := ((List.range n).map f).toArray
def add (x y : P) : P := tab (max x.size y.size) fun i => x.getD i 0+y.getD i 0
def mul (x y : P) : P := Id.run do
  if x.size==0 || y.size==0 then return #[]
  let mut r := Array.mkArray (x.size+y.size-1) (0:Int)
  for i in [:x.size] do
    if x[i]! != 0 then
      for j in [:y.size] do r := r.set! (i+j) (r[i+j]!+x[i]!*y[j]!)
  return r
def table (n : Nat) (ports chords : List Nat) : Array P := Id.run do
  let paths := ports.toArray
  let mut cyc : Array Nat := #[0]
  for c in chords do cyc := cyc ++ (cyc.map (· ^^^ c))
  return tab (2^ports.length) fun s => Id.run do
    if ((List.range ports.length).filter s.testBit).length%2!=0 then return #[]
    let mut u := 0
    for i in [:paths.size] do
      if s.testBit i then u := u ^^^ paths[i]!
    let mut p := Array.mkArray (n+1) (0:Int)
    for c in cyc do
      let k := ((List.range n).filter (u ^^^ c).testBit).length
      p := p.set! k (p[k]!+1)
    return p
def residual : Array Nat := #[15,382,3328,21645,108811,433371,1414203,3796513,8252705,
  14302962,19579611,21129163,18500521,15322922,16499398,23097326,30589449,32867606,
  27830398,18610007,9903845,4224531,1447583,396713,86055,14434,1799,153,7]
def gapCheck : Bool := Id.run do
  let l := table 19 [13,513,4353,37,69] [23,3456,42115,148611,200963,393255]
  let r := table 19 [1,4145,32836,4,98308] [394,1043,6675,45077,282649,163852]
  let m := table 26 [1,65585,1048644,4,3145732,386,16386,131089,1154,2178]
    [650,8211,102419,1376277,17367065,5242892,25296921,50332810]
  let mut full : P := #[]
  let mut lm : P := #[]
  let mut mr : P := #[]
  for i in [:32] do
    lm := add lm (mul l[i]! m[i]!)
    mr := add mr (mul r[i]! m[32*i]!)
    for j in [:32] do
      full := add full (mul (mul l[i]! r[j]!) m[i+32*j]!)
  let lhs := mul full m[0]!
  let rhs := mul lm mr
  let rs : P := tab 57 fun i => if i%2==0 then Int.ofNat residual[i/2]! else 0
  let target := mul (Array.mkArray 10 (0:Int) ++ #[1,0,-4,0,6,0,-4,0,1]) rs
  return lhs.size≤91 && rhs.size≤91 && target.size≤91 &&
    (List.range 91).all fun i => lhs.getD i 0-rhs.getD i 0 == target.getD i 0
theorem exact_gap : gapCheck=true ∧ residual.all (fun n => decide (0<n))=true := by native_decide

open scoped BigOperators in
theorem pack_first {I J : Type*} [Fintype I] [Fintype J] (l : I → ℝ) (r : J → ℝ)
    (m : I → J → ℝ) :
    (∑ i, l i * ∑ j,m i j * r j) = ∑ i, ∑ j,(l i * r j)*m i j := by
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring
end WingPack16
