import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace PairWalk146
open scoped BigOperators

/-- Sites on the square [-5,5]², row-major. Every closed walk excluded
    by the boundary would already need at least twelve jumps. -/
def hood (p : Nat) : List Nat :=
  (if p%11>0 then [p-1] else []) ++ (if p%11<10 then [p+1] else []) ++
  (if p≥11 then [p-11] else []) ++ (if p<110 then [p+11] else [])
def sz := 121
def origin := 60
def hoods := ((List.range sz).map hood).toArray
abbrev V := Array Nat
def zeroOne : V := Array.mkArray sz 0
def zeroTwo : V := Array.mkArray (sz*sz) 0
def ntimes (n : Nat) (step : V → V) (start : V) : List V :=
  match n with
  | 0 => [start]
  | k+1 => start :: ntimes k step (step start)
def walk1 (v : V) : V := Id.run do
  let mut out:=zeroOne
  for p in List.range sz do
    let d:=v[p]!
    if d != 0 then
      for x in hoods[p]! do out:=out.set! x (out[x]!+d)
  return out
def walk2 (v : V) : V := Id.run do
  let mut out:=zeroTwo
  for i in List.range (sz*sz) do
    let d:=v[i]!
    if d != 0 then
      let x:=i/sz
      let y:=i%sz
      for z in hoods[x]! do
        if z != y then
          let j:=z*sz+y
          out:=out.set! j (out[j]!+d)
      for z in hoods[y]! do
        if z != x then
          let j:=x*sz+z
          out:=out.set! j (out[j]!+d)
  return out
def start2 (v : V) : V := (List.range sz).foldl
    (fun a p => if p=origin then a else a.set! (p*sz+origin) v[p]!) zeroTwo
def ending (v w : V) := (List.range sz).foldl
    (fun a p => a + v[origin*sz+p]! * w[p]!) 0
def key (i j k : Nat) := 121*i+11*j+k
def counted : V := Id.run do
  let single:=(ntimes 10 walk1 (zeroOne.set! origin 1)).toArray
  let mut ans:=Array.mkArray 1331 0
  for i in List.range 11 do
    let mut v:=start2 single[i]!
    for j in List.range (11-i) do
      for k in List.range (11-i-j) do
        ans:=ans.set! (key i j k) (ending v single[k]!)
      if i+j<10 then v:=walk2 v
  return ans

def positiveTable : List (Nat × Nat × Nat × Nat) :=
  [(1,2,1,12),(1,2,3,108),(1,2,5,1200),(1,2,7,14700),
   (1,3,2,120),(1,3,4,1536),(1,3,6,19800),(1,4,1,416),(1,4,3,4428),
   (1,4,5,53300),(1,5,2,5820),(1,5,4,78512),(1,6,1,15444),
   (1,6,3,185076),(1,7,2,259704),(1,8,1,623616),
   (2,3,1,120),(2,3,3,1080),(2,3,5,12000),(2,4,2,1532),(2,4,4,19648),
   (2,5,1,5820),(2,5,3,63120),(2,6,2,92480),(2,7,1,259704),
   (3,2,1,108),(3,2,3,972),(3,2,5,10800),(3,3,2,1080),(3,3,4,13824),
   (3,4,1,4428),(3,4,3,46008),(3,5,2,63120),(3,6,1,185076),
   (4,3,1,1536),(4,3,3,13824),(4,4,2,19648),(4,5,1,78512),
   (5,2,1,1200),(5,2,3,10800),(5,3,2,12000),(5,4,1,53300),
   (6,3,1,19800),(7,2,1,14700)]
def expected : V := positiveTable.foldl
    (fun v (i,j,k,z) => v.set! (key i j k) z) (Array.mkArray 1331 0)
theorem allCoefficients : counted = expected := by native_decide

def equalGaps (d : Nat) : Rat := positiveTable.foldl (fun s (i,j,k,z) =>
    if i+j+k=d then s+(z:Rat)/((i.factorial*j.factorial*k.factorial:Nat):Rat) else s) 0
theorem equalGapCoefficients :
    (equalGaps 4,equalGaps 6,equalGaps 8,equalGaps 10) =
      (6,166/3,26669/120,147589/280) := by native_decide

theorem geometricTail (u : Nat → ℝ) (q : ℝ)
    (h : ∀ j, u (j+1) ≤ q*u j) (m : Nat) :
    (1-q)*(∑ j in Finset.range m,u j)+u m ≤ u 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [h m]

def lower : Rat := 24116166106874664450607678235663241/5070602400912917605986812821504
def upper : Rat := 6029041526718755541669331190690761/1267650600228229401496703205376
def timeTail : Rat := 4*55^3 * 4^39 / (39 : Nat).factorial / (1-4/40)
def spaceTail : Rat := 8*12^3 * 2^26 / (26 : Nat).factorial / (1-4/27)
theorem rationalEnclosure :
    475607515638235798/10^14 ≤ lower ∧
    upper+timeTail+spaceTail ≤ 475607515638242854/10^14 := by native_decide

#print axioms allCoefficients
#print axioms equalGapCoefficients
#print axioms geometricTail
#print axioms rationalEnclosure

end PairWalk146
