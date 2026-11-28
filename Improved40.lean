import Collective39

namespace Improved40
-- Conditional on FK cluster sizes, average over independent fair signs.
noncomputable def raw (k : Nat) : List ℝ → ℝ → ℝ

  | [], a => a^k
  | x::ys, a => (raw k ys (a+x) + raw k ys (a-x))/2

noncomputable def powerSum (k : Nat) (xs : List ℝ) : ℝ := (xs.map (·^k)).sum

theorem moment2 (xs : List ℝ) (a : ℝ) :
    raw 2 xs a = a^2 + powerSum 2 xs := by
  induction xs generalizing a with
  | nil => simp [raw,powerSum]
  | cons x xs ih => simp only [raw,ih,powerSum,List.map_cons,List.sum_cons]; ring

theorem moment4 (xs : List ℝ) (a : ℝ) :
    raw 4 xs a = a^4+6*a^2*powerSum 2 xs+3*(powerSum 2 xs)^2-2*powerSum 4 xs := by
  induction xs generalizing a with
  | nil => simp [raw,powerSum]
  | cons x xs ih => simp only [raw,ih,powerSum,List.map_cons,List.sum_cons]; ring

-- Test the leading cancellation and the next feedback on three genuine widths.
def bits := 960
def trim (v : Nat) := v &&& ((1 <<< (bits*19))-1)
def graph (w : Nat) := ((List.range w).map (fun i => 3 <<< (2*i))) ++
    ((List.range (2*w-2)).map (fun i => 5 <<< i))
def step (w : Nat) (v : Array Nat) :=
  let indices := Array.range (2^(2*w))
  let h := (graph w).foldl (fun (a : Array Nat) (e : Nat) =>
    indices.map fun i => trim (a[i]! + (a[i ^^^ e]! <<< bits))) v
  indices.map fun i => trim (h[i]! <<< (bits*((List.range (2*w)).filter (fun j => i.testBit j)).length))
def pieces (v : Array Nat) (j : Nat) : Nat × Nat := Id.run do
  let a := 1 <<< (2*j)
  return (v[0]!*v[15*a]!+v[9*a]!*v[6*a]!,v[5*a]!*v[10*a]!+v[3*a]!*v[12*a]!)
def test (w : Nat) (data : List (Nat × Nat)) : Bool := Id.run do
  let v := (List.range 10).foldl (fun a _ => step w a) ((Array.mkArray (2^(2*w)) 0).set! 0 1)
  let (e,f) := pieces v 0
  return data.all fun (j,k) =>
    let (a,b) := pieces v j
    trim (a+2*f) == trim (b+2*e+(k <<< (bits*18)))
theorem position_feedback : test 4 [(1,16)] && test 5 [(1,112)] &&
    test 6 [(1,112),(2,208)] := by native_decide
end Improved40


namespace Improved40
-- Three potential dimers on six marked sites. An activated dimer carries
-- one fair cluster sign. Every inactive endpoint carries its own fair sign.
def evenMasks : List Nat := [0,3,5,6]
def oddMasks : List Nat := [1,2,4,7]
def successes (law : List Nat) (requires : Nat) :=
  (law.filter (fun m => m &&& requires == requires)).length
theorem matching_marginals :
    (List.range 7).all (fun r => successes evenMasks r == successes oddMasks r) = true ∧
    successes evenMasks 7 = 0 ∧ successes oddMasks 7 = 1 ∧
    successes evenMasks 3 = 1 ∧ successes evenMasks 4 = 2 := by decide

-- Reweight by 1+t*s5*s6 and measure s1*s2*s3*s4.
theorem split_after_bond (t : ℝ) (ht : 0<t) :
    ((1+t)/(4+2*t)-1/(4+2*t)) = t/(4+2*t) ∧ 0 < t/(4+2*t) := by
  constructor
  · rw [← sub_div]; ring
  · positivity
end Improved40

namespace Improved40
-- Exact rational coupling 41/188, common denominator cleared in every gate.
def rationalStep4 (v : Array Nat) :=
  let indices := Array.range 256
  let h := (graph 4).foldl (fun (a : Array Nat) (e : Nat) =>
    indices.map fun i => 188*a[i]!+41*a[i ^^^ e]!) v
  indices.map fun i =>
    let k := ((List.range 8).filter (fun j => i.testBit j)).length
    h[i]! * 41^k * 188^(8-k)

def width4Sign : Bool := Id.run do
  let v := (List.range 10).foldl (fun a _ => rationalStep4 a) ((Array.mkArray 256 0).set! 0 1)
  let (a,b) := pieces v 1
  let (e,f) := pieces v 0
  return decide (a+2*f < b+2*e)
theorem exact_negative_at_probe : width4Sign=true := by native_decide
end Improved40
