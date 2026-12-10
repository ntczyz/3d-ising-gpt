import Lean.Data.HashMap
import Mathlib.Tactic.Ring

namespace BulkFour139

abbrev Counts := Lean.HashMap Nat Nat
def count (h : Counts) (q : Nat) := (h.find? q).getD 0
def addCount (h : Counts) (q n : Nat) := h.insert q (count h q + n)
def clearBit (q : Nat) := q &&& (q-1)
def four (q : Nat) : Bool :=
  let z := clearBit (clearBit (clearBit q))
  z != 0 && clearBit z == 0

def edges (a b copies : Nat) : Array Nat := Id.run do
  let mut es := #[]
  for r in [:copies] do
    for y in [:b] do
      for x in [:a] do
        let v := r*a*b + y*a + x
        if x+1 < a then es := es.push (2^v + 2^(v+1))
        if y+1 < b then es := es.push (2^v + 2^(v+a))
  return es

-- Three Newton coefficients for one replicated graph, in degree six.
def overlaps (a b copies : Nat) : Nat × Nat × Nat := Id.run do
  let es := edges a b copies
  let mut pairs : Counts := {}
  let mut cap : Counts := {}
  let mut nearCap : Counts := {}
  for i in [:es.size] do
    for j in [i+1:es.size] do
      let q := es[i]! ^^^ es[j]!
      pairs := addCount pairs q 1
      if four q then cap := addCount cap q 1
      for k in [j+1:es.size] do
        let p := q ^^^ es[k]!
        if four p then nearCap := addCount nearCap p 1
  let mut endCorrection := 0
  for i in [:es.size] do
    for j in [i+1:es.size] do
      let q := es[i]! ^^^ es[j]!
      for k in [j+1:es.size] do
        let p := q ^^^ es[k]!
        for l in [k+1:es.size] do
          endCorrection := endCorrection + count cap (p ^^^ es[l]!)
  let mut hop : Counts := {}
  let capList := cap.toList
  for (q,n) in capList do
    for e in es do
      let p := q ^^^ e
      if four p then hop := addCount hop p n
  let mut joined := 0
  for (d,w) in pairs.toList do
    for (q,c) in capList do
      joined := joined + w*c*count cap (q ^^^ d)
  let normNear := nearCap.toList.foldl (fun t x => t + x.2*x.2) 0
  let mix := hop.toList.foldl (fun t x => t + x.2*count nearCap x.1) 0
  let normHop := hop.toList.foldl (fun t x => t + x.2*x.2) 0
  return (2*endCorrection + normNear, 2*mix + joined, normHop)

def logSix (a b : Nat) : Int × Int × Int :=
  let x := overlaps a b 1
  let y := overlaps a b 2
  let z := overlaps a b 3
  let f := fun (u v w : Nat) => (18 : Int)*u - 9*v + 2*w
  (f x.1 y.1 z.1, f x.2.1 y.2.1 z.2.1, f x.2.2 y.2.2 z.2.2)

theorem box33 : logSix 3 3 = (-1656,-4752,-4704) := by native_decide
theorem box34 : logSix 3 4 = (-2544,-7464,-7584) := by native_decide
theorem box44 : logSix 4 4 = (-3888,-11664,-12096) := by native_decide

def mixed (z y x : Int × Int × Int) : Int × Int × Int :=
  (z.1 - 2*y.1 + x.1, z.2.1 - 2*y.2.1 + x.2.1, z.2.2 - 2*y.2.2 + x.2.2)

theorem square_bulk_table :
    mixed (logSix 4 4) (logSix 3 4) (logSix 3 3) = (6*(-76),6*(-248),6*(-272)) := by
  rw [box44, box34, box33]
  decide

-- Translating a shape of spans p and q inside successively shorter boxes.
theorem translations (a b p q : Nat) (hp : p < a) (hq : q < b) :
    ((a-p : Nat) : Int)*(b-q : Nat) - ((a-1-p : Nat) : Int)*(b-q : Nat) -
    ((a-p : Nat) : Int)*(b-1-q : Nat) + ((a-1-p : Nat) : Int)*(b-1-q : Nat) = 1 := by
  have h₁ : (a-p : Nat) = a-1-p+1 := by omega
  have h₂ : (b-q : Nat) = b-1-q+1 := by omega
  rw [h₁,h₂]
  push_cast
  ring

#print axioms square_bulk_table
#print axioms translations
end BulkFour139
