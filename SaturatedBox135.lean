import Lean

namespace SaturatedBox135

/-- Planar bonds of the open 3x3 square, using vertex label x+3y. -/
def sliceEdges : List (Nat × Nat) :=
  (List.range 9).bind fun v =>
    (if v % 3 < 2 then [(v, v+1)] else []) ++
    (if v / 3 < 2 then [(v, v+3)] else [])

def tab (f : Nat → Nat) : Array Nat := ((List.range 512).map f).toArray
def bits (s : Nat) := ((List.range 9).filter s.testBit).length

/-- Base 2^55 exceeds the total number of subsets of the 54 box edges. -/
def slot : Nat := 55
def planar (middle : Bool) (initial : Array Nat) : Array Nat :=
  sliceEdges.foldl (fun old e =>
    let mask := (1 <<< e.1) ||| (1 <<< e.2)
    let forced := middle && (e.1 == 4 || e.2 == 4)
    tab fun s => (if forced then 0 else old[s]!) + (old[s ^^^ mask]! <<< slot)) initial

/-- Both outer planes have the same source table. Every odd endpoint must
select its vertical edge, and the central vertical edge must be present. -/
def outer : Array Nat :=
  let inner := planar false (tab fun s => if s = 0 then 1 else 0)
  tab fun s => if s.testBit 4 then inner[s]! <<< (slot * bits s) else 0

/-- Propagate through the forced middle-plane bonds and match its parity
mask to the lower outer slice, enforcing even degree at every vertex. -/
def slicePartition : Nat :=
  let a := outer
  let b := planar true a
  (List.range 512).foldl (fun total s => total + a[s]! * b[s]!) 0

def expectedEven : List Nat :=
  [0,0,0,0,0,0,8,168,1608,9616,42120,147864,422600,947424,
   1591512,1939032,1681560,1027728,437400,122472,17496]

/-- Explicit base digits, including all vanishing high and odd degrees. -/
def coefficientTable : List Nat :=
  (List.range 55).map fun d => if d % 2 = 0 then expectedEven.getD (d/2) 0 else 0

def pack (digits : List Nat) : Nat := digits.foldr (fun a n => a + (n <<< slot)) 0

theorem geometry : sliceEdges.length = 12 ∧
    (sliceEdges.filter (fun e => e.1 == 4 || e.2 == 4)).length = 4 := by decide

theorem table_constraints : coefficientTable.foldl (· + ·) 0 = 2^23 ∧
    coefficientTable.all (fun n => n % 8 == 0) = true := by decide

theorem all_coefficients : slicePartition = pack coefficientTable := by native_decide

#print axioms geometry
#print axioms table_constraints
#print axioms all_coefficients
end SaturatedBox135
