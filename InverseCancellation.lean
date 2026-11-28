import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace InverseCancellation
def vertices := List.range 8
def ports := (List.range 256).filter fun s => (vertices.filter s.testBit).length==4
def edgeMasks := vertices.bind fun i =>
  ((List.range 3).filter fun k => !(i.testBit k)).map fun k => 2^i+2^(i+2^k)
abbrev Poly := Array Nat
def product (r s : Poly) := Id.run do
  let mut v := Array.mkArray (r.size+s.size-1) 0
  for i in [:r.size] do
    for j in [:s.size] do
      v := v.set! (i+j) (v[i+j]!+r[i]!*s[j]!)
  return v
def ht : Array Poly := Id.run do
  let mut states := #[(0,0)]
  for e in edgeMasks do
    let old := states
    for (s,k) in old do states := states.push (s ^^^ e,k+1)
  let mut rows := Array.mkArray 256 (Array.mkArray 13 0)
  for (s,k) in states do
    let r := rows[s]!
    rows := rows.set! s (r.set! k (r[k]!+1))
  return rows
def splits (s : Nat) :=
  (((List.range 256).filter (fun p =>
    (p &&& s)==p && p.testBit ((vertices.filter s.testBit).head!) &&
    (vertices.filter p.testBit).length==2))).map fun p => product ht[p]! ht[s ^^^ p]!
def zeros (s : Nat) :=
  let rows := splits s
  let z := product ht[0]! ht[s]!
  (rows.filter fun r => (List.range 25).all fun k =>
    z[k]!+2*r[k]! == (rows.map fun q => q[k]!).foldl (·+·) 0).length
def face (s : Nat) := (List.range 3).any fun i =>
  let vs := vertices.filter s.testBit
  vs.all (fun j => j.testBit i) || vs.all (fun j => !(j.testBit i))
theorem pfaffian_catalogue : ports.length = 70 ∧ (ports.filter face).length=6 ∧
    ports.all (fun s => zeros s == (if face s then 1 else 0)) := by native_decide

-- Conditional weight with x=exp(2K)-1 (constant per bond removed).
def oddBits (u : Nat) := (vertices.filter u.testBit).length % 2 == 1
def logProducts (s : Nat) := Id.run do
  let mut rows := Array.mkArray 256 (Array.mkArray 13 0)
  for spins in [:256] do
    let m := (edgeMasks.filter fun e => !oddBits (spins &&& e)).length
    let i := spins &&& s
    let r := rows[i]!
    rows := rows.set! i (((List.range 13).map fun j => r[j]! + m.choose j).toArray)
  let mut even := #[1]
  let mut odd := #[1]
  for i in [:256] do
    if i &&& s == i then
      if oddBits i then odd := product odd rows[i]! else even := product even rows[i]!
  return (even,odd)
-- For each hidden vertex grow its hidden component before testing its ports.
def neighbours (v : Nat) := (List.range 3).map fun j => v ^^^ (2^j)
def expand (s : Nat) := (vertices.filter s.testBit).foldl (fun m v =>
  (neighbours v).foldl (fun n j => n ||| 2^j) m) s
def uncovered (s kept : Nat) := (vertices.filter fun v => !kept.testBit v).any fun v =>
  let c := (List.range 7).foldl (fun m _ => expand m &&& (255 ^^^ kept)) (2^v)
  expand c &&& s == s
def touchesAll (s : Nat) := uncovered s s
def signTest (s : Nat) :=
  let (e,o) := logProducts s
  ((List.range 97).all fun j => e[j]! ≤ o[j]!) &&
    ((e != o) == touchesAll s)
theorem log_catalogue : (ports.filter touchesAll).length=60 ∧
    ports.all signTest := by native_decide
def minimumExtra (s : Nat) := ((List.range 256).filter fun extra =>
  extra &&& s == 0 && !(uncovered s (s ||| extra))).foldl
  (fun best extra => min best (vertices.filter extra.testBit).length) 9
theorem separator_budget : (ports.map minimumExtra).count 0=10 ∧
    (ports.map minimumExtra).count 1=54 ∧ (ports.map minimumExtra).count 2=6 := by native_decide
end InverseCancellation
