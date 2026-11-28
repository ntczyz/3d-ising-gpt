import CubeLT130
namespace CubeLTInverse130
open CubeLT130
-- Coordinate compression in the 6 by 5 by 5 box and its three inverse passes.
abbrev State := Nat × Nat
def pcAux : Nat → Nat → Nat
  | 0,_ => 0
  | t+1,n => if n=0 then 0 else 1+pcAux t (n &&& (n-1))
def pc (s : Nat) := pcAux 150 s
structure Diagram where
  mask : Nat
  size : Nat
  rowcost : Nat

def diagrams : Array Diagram := Id.run do
  let mut ds := #[]
  for k in [:6^5] do
    let h := (Array.range 5).map fun j => (k/6^j)%6
    if (List.range 4).all (fun j => h[j]!≥h[j+1]!) then
      let m := ((List.range 5).map (fun j => ((1<<<h[j]!)-1)<<<(5*j))).sum
      let r := h[0]!-h[4]!+(h.filter (fun x => 0<x && x<5)).size
      ds := ds.push ⟨m,pc m,r⟩
  return ds
def seedTail (ds : Array Diagram) : Nat → Diagram → State → Array State
  | 0,_,st => if pc st.1≤75 then #[st] else #[]
  | k+1,old,(m,e) => Id.run do
    let mut out := #[]
    for d in ds do
      let cost := e+d.rowcost+(old.size-d.size)
      if (old.mask &&& d.mask)==d.mask && cost≤13 then
        out := out ++ seedTail ds k d (m+(d.mask<<<(25*(5-k))),cost)
    return out
def seeds : Array State := Id.run do
  let ds := diagrams
  let mut out := #[]
  for d in ds do
    out := out ++ seedTail ds 5 d (d.mask,d.rowcost)
  return out

def side (axis : Nat) := if axis==0 then 6 else 5
def stride (axis : Nat) := if axis==0 then 25 else if axis==1 then 5 else 1
def coord (v axis : Nat) := (v / stride axis)%side axis
structure Word where
  bits : Nat
  scattered : Nat
  count : Nat
  extra : Nat
deriving Inhabited
structure Fiber where
  mask : Nat
  words : Array (Array Word)
  neighbors : Array (Nat × Nat)
deriving Inhabited
def fibers (axis : Nat) := Id.run do
  let roots := (Array.range 150).filter (fun v => coord v axis==0)
  let n := side axis
  let mut lines : Array Fiber := #[]
  for v in roots do
    let scatter (s : Nat) := ((List.range n).map (fun j =>
      if s.testBit j then 1<<<(v+stride axis*j) else 0)).sum
    let words := (Array.range (1<<<n)).map fun s =>
      let k := pc s
      let extra := pc ((s ^^^ (s>>>1)) &&& ((1<<<(n-1))-1))- (if 0<k && k<n then 1 else 0)
      (⟨s,scatter s,k,extra⟩ : Word)
    let sorted := (Array.range (n+1)).map fun k => words.filter fun a => a.count==k
    let mut nb := #[]
    for i in [:roots.size] do
      for k in [:3] do
        if k != axis && coord v k>0 && v==roots[i]!+stride k then nb := nb.push (i,k)
    lines := lines.push ⟨scatter ((1<<<n)-1),sorted,nb⟩
  return lines

structure Step where
  words : Array Word
  neighbors : List (Nat × Nat × Bool)
def steps (fs : Array Fiber) (s axis : Nat) := Id.run do
  let counts := fs.map (fun f => pc (f.mask &&& s))
  let mut active := #[]
  for i in [:fs.size] do
    if counts[i]!>0 then active := active.push i
  let mut todo : Array Step := #[]
  for i in active do
    let mut nb := []
    for (j,k) in fs[i]!.neighbors do
      if counts[j]!>0 then
        let pos := active.toList.indexOf j
        let gap := (counts[i]!-counts[j]!)+(counts[j]!-counts[i]!)
        nb := (pos,gap,decide (k<axis))::nb
    todo := todo.push ⟨fs[i]!.words[counts[i]!]!,nb⟩
  return todo.toList

def fan (todo : List Step) (chosen : Array Nat) (s e : Nat) (acc : Array State) : Array State :=
  match todo with
  | [] => acc.push (s,e)
  | f::tl => f.words.foldl (fun a w =>
      let c := f.neighbors.foldl (fun cost (j,g,compressed) =>
        let p := chosen[j]!
        if compressed && (p &&& w.bits)!=w.bits then 14
        else cost+(pc (p ^^^ w.bits)-g)) (e+w.extra)
      if c≤13 then fan tl (chosen.push w.bits) (s ||| w.scattered) c a else a) acc
def stage (axis : Nat) (states : Array State) := Id.run do
  let fs := fibers axis
  return states.foldl (fun a (s,e) => fan (steps fs s axis) #[] 0 e a) #[]

def rims := (Array.range 6).map fun j =>
  ((List.range 150).map (fun i => if coord i (j/2)==(if j%2==0 then 0 else side (j/2)-1)
    then 1<<<i else 0)).sum
def packedCounts := Id.run do
  let rs := rims
  let marker := (1<<<62)+(1<<<87)
  let half := stage 0 (stage 1 (stage 2 seeds))
  let mut free := 0
  let mut fdis := 0
  let mut wired := 0
  let mut wdis := 0
  for (s,e) in half do
    let wrong := pc (marker &&& s)==1
    let mult := if pc s==75 then 1 else 2
    let x := mult<<<(24*e)
    free := free+x
    if wrong then fdis := fdis+x
    let outside := (rs.map (fun r => pc (s &&& r))).toList.sum
    let rimCount := 170
    for f in (if mult==2 then [outside,rimCount-outside] else [outside]) do
      if e+f≤13 then
        let k := 1<<<(24*(e+f))
        wired := wired+k
        if wrong then wdis := wdis+k
  return [free,fdis,wired,wdis]
def pack (a : List Int) := ((List.range a.length).map (fun j => (a.getD j 0).toNat<<<(24*j))).sum
theorem large_grid : packedCounts = ([zLarge false,dLarge false,zLarge true,dLarge true].map pack) := by
  native_decide
end CubeLTInverse130



