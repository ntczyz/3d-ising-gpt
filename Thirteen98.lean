import Conditional98
import Lean.Data.HashMap

namespace Thirteen98
abbrev Pt := Int × Int × Int
abbrev Src := List Pt
abbrev Tab := Lean.HashMap Src Nat

def dirs : List Pt := [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def sub (p q : Pt) : Pt := (p.1-q.1,p.2.1-q.2.1,p.2.2-q.2.2)
def canon (p : Src) : Src :=
  let q := p.mergeSort (fun a b => a.1<b.1 || (a.1==b.1 &&
    (a.2.1<b.2.1 || (a.2.1==b.2.1 && a.2.2≤b.2.2))))
  q.map (fun x => sub x (q.headD (0,0,0)))
def parityAdd (p : Src) (x : Pt) := if p.contains x then p.erase x else x::p
def step (other add : Src) : Src := canon (add.foldl parityAdd other)
def pairGap : List Int → Nat
  | x::y::zs => (y-x).natAbs + pairGap zs
  | _ => 0
def gap (p : Src) := [fun x : Pt => x.1, fun x : Pt => x.2.1, fun x : Pt => x.2.2].foldl
  (fun n f => n+pairGap ((p.map f).mergeSort (·≤·))) 0

-- Compute the actual Walsh quotient coefficients mod 16; no coefficients
-- from a table of the physical correlation enter here.
def moves (dim order : Nat) : Array (List (Nat × Src × Nat)) := Id.run do
  let ds := (dirs.take (2*dim)).toArray
  let masks := List.range (2^ds.size)
  let ss := (masks.map (fun m => ((List.range ds.size).filter (fun i =>
    m.testBit i)).map (fun i => ds[i]!))).toArray
  let mut coeff := #[Array.mkArray masks.length 0]
  let mut out : Array (List (Nat × Src × Nat)) := #[[]]
  for h in [1:order+1] do
    let mut row := #[]
    let mut updates := []
    for m in masks do
      let lead := if ss[m]!.length == h && h%2==1 then 1 else 0
      let mut s := 0
      for mask in masks.tail! do
        let j := ss[mask]!.length
        if j%2==0 && j≤h then s:=s+coeff[h-j]![m ^^^ mask]!
      let c := (lead+16-s%16)%16
      row := row.push c
      if c != 0 then updates := (h,ss[m]!,c)::updates
    coeff := coeff.push row
    out := out.push updates
  return out

def cutoff (dim order : Nat) : Nat := Id.run do
  let mv := moves dim order
  let mut tables : Array Tab := Array.mkArray (order+1) {}
  let start : Src := [(0,0,0),(1,0,0)]
  tables := tables.set! order (({} : Tab).insert start 1)
  for index in [:order] do
    let k := order-index
    let here := tables[k]!
    for h in [1:k+1] do
      let j := k-h
      let mut tab := tables[j]!
      for (_,add,c) in mv[h]! do
        for (p,w) in here.toList do
          let weight := w*c%16
          if weight != 0 && !p.isEmpty then
            let next := step p.tail! add
            if next.length≤2*j && (j>0 || next.isEmpty) then
              let g := gap next
              if g≤j && (j-g)%2==0 then
                tab := tab.insert next (((tab.find? next).getD 0+weight)%16)
      tables := tables.set! j tab
  return (tables[0]!.find? []).getD 0

theorem residues : cutoff 2 13=14 ∧ cutoff 3 13=4 := by native_decide
theorem mismatch : (4+16-((2*14)%16))%16=8 := by decide
end Thirteen98
