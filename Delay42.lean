import Return34Rank
namespace Delay42
open Return34Rank (indexRows inverse)
def ports := [0,3,5,12,17,18,29,68,85,86,101,113]
def design := Return34.reps.filter fun r => (Return34.orbit r).any fun s => s &&& 117 == s
theorem geometry : design=ports ∧ (List.range 3).all (fun i => ports.all (fun r => Return34.wt i r == 0))=true := by native_decide

def step (t : Nat) (v : Array Nat) :=
  let h := Hidden31.edges.foldl (fun a e => (Array.range 512).map (fun i => (a[i]!+t*a[i ^^^ e]!)%101)) v
  (Array.range 512).map fun i => h[i]!*(t^(Hidden31.sourceSize i)%101)%101
def trace (t r : Nat) := Id.run do
  let o := Return34.orbit r
  let mut v := (Array.range 512).map fun s => if o.contains s then 1 else 0
  let mut acc := #[]
  for _ in List.range 7 do
    acc := acc.push ((ports.map (fun s => v[s]!)).toArray)
    v := step t v
  return acc

def check (t : Nat) : Bool := Id.run do
  let out := (ports.map (trace t)).toArray
  let h := indexRows 48 fun i j => ((out[j%12]!)[i/12+j/12]!)[i%12]!
  let b := inverse 48 h
  return (List.range 48).all fun i => (List.range 48).all fun j =>
    ((List.range 48).foldl (fun z k => z+(h[i]!)[k]!*(b[k]!)[j]!) 0)%101 == (if i==j then 1 else 0)
theorem rank48 : (check 16 && check 51 && check 62)=true := by native_decide
end Delay42
