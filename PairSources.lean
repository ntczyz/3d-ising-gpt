import Mathlib.Tactic.Ring

namespace PairSources
abbrev Site := ℤ × ℤ × ℤ
def add (p q : Site) : Site := (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)
def sub (p q : Site) : Site := (p.1-q.1,p.2.1-q.2.1,p.2.2-q.2.2)
def axes : List Site := [(1,0,0),(0,1,0),(0,0,1)]
def centre (n : ℤ) : Site := ((n+2)/3,(n+1)/3,n/3)
def periodic (p : Site) : Site :=
  let k := 2*((p.1+p.2.1+p.2.2)/6)
  sub p (k,k,k)
def near (p : Site) := axes.bind fun e => [periodic (add p e),periodic (sub p e)]
def chain (r : Site) : List Site :=
  ((List.range 6).map fun n : ℕ => add r (centre n)) ++
  ([0,2,4].map fun n : ℕ => add (add r (centre ((n:ℤ)-1))) (axes[n%3]!))
def a : Site := (0,0,0)
def b : Site := (2,-1,-1)
def iface := ((chain a).bind near).eraseDups.filter fun p =>
  !(chain a).contains p && !(chain b).contains p && ((chain b).bind near).contains p
def edges (r : Site) := Id.run do
  let inside := chain r
  let pts := inside ++ iface
  let mut masks := #[]
  for i in [:inside.length] do
    for j in [i+1:pts.length] do
      if (near pts[i]!).contains pts[j]! then
        masks := masks.push (2^i+2^j)
  return masks
def histogram (r : Site) := Id.run do
  let mut states := #[(0,0)]
  for e in edges r do
    let old := states
    for (mask,k) in old do
      states := states.push (mask ^^^ e,k+1)
  let mut hist := Array.mkArray 32 (Array.mkArray 20 0)
  for (mask,k) in states do
    if mask%512=0 then
      let s := mask/512
      let row := hist[s]!
      hist := hist.set! s (row.set! k (row[k]!+1))
  return hist
def lowCoeffs (weight : Nat) := Id.run do
  let h := histogram a
  let j := histogram b
  let mut out := Array.mkArray 9 0
  for s in [:32] do
    if ((List.range 5).filter s.testBit).length=weight then
      for n in [:9] do
        for k in [:n+1] do
          out := out.set! n (out[n]!+h[s]![k]!*j[s]![n-k]!)
  return out
theorem graph_size : iface.length=5 ∧ (edges a).size=19 ∧ (edges b).size=19 := by native_decide
theorem first_sources :
    ((lowCoeffs 2).extract 0 5 = #[0,0,0,0,3]) ∧
    lowCoeffs 4 = #[0,0,0,0,0,0,0,0,1] := by native_decide
#print axioms first_sources
end PairSources
