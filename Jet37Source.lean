import Jet37
namespace Jet37Source
open Feedback35 (tab edges)
open Jet36 (Word Terms)
abbrev Vec := Array Int

-- Build the actual signed planar high-temperature edge-subset polynomials.
def bonds (w : Nat) : Array Vec := Id.run do
  let n:=4^w
  let mut a:=tab (w+7) fun d => tab n fun s => (if d=0 ∧ s=0 then 1 else 0 : Int)
  for e in edges w do
    let old:=a
    a:=tab (w+7) fun d => if d=0 then old[0]! else
      tab n fun s => (old[d]!)[s]! - (old[d-1]!)[s ^^^ e]!
  return a
def lookupRow (t : List (Word × Vec)) (w : Word) : Vec := (t.lookup w).getD #[]
def evaluate (w : Nat) : Array Int := Id.run do
  let n:=4^w
  let size:=tab n fun s => ((List.range (2*w)).filter fun i => s.testBit i).length
  let a:=bonds w
  let m:=tab 7 fun h => (List.range n).filterMap (fun p =>
    let c : Int:= (-1)^h*(a[h]!)[p]!
    if c=0 then none else some (p,c))
  let (rows,grams):=Jet37.solve
  let all:=(rows++grams).toList.join.map Prod.fst
  let words:=((all.bind fun v => (List.range v.length).map fun i => v.take (i+1)).eraseDups).mergeSort
      (fun p q => p.length≤q.length)
  let mut cache : List (Word × Vec) := []
  for word in words do
    let (a₀,_) := word.head!
    let (h,d) := word.getLast!
    let prev:=lookupRow cache word.dropLast
    let v:= if word.length=1 then tab n (fun s =>
        if size[s]!%2=0 then (a[size[s]!/2+a₀]!)[s]! else 0) else
      tab n (fun s => Id.run do
        let mut total:=0
        for (p,c) in m[h]! do
          let r:=s ^^^ p
          if (size[r]! : Int)+d=size[s]! then total:=total+c*prev[r]!
        return total)
    cache:=(word,v)::cache
  let values:=(rows++grams).map (fun t => t.map (fun (p,c) => (lookupRow cache p,c)))
  let mut result:=Array.mkArray (w+1) (0:Int)
  for s in List.range n do
    let k:=size[s]!
    if k%2=0 then
      let v:=values.map (fun t => (t.map fun (v,c) => c*v[s]!).sum)
      result:=result.modify (k/2) (·+2*v[0]!*v[6]!+2*v[1]!*v[5]!+2*v[2]!*v[4]!+v[3]! ^ 2)
      if k+2≤2*w then result:=result.modify ((k+2)/2) (·-2*v[7]!*v[9]!-v[8]! ^ 2)
      if k≥2 then result:=result.modify ((k-2)/2) (·-2*v[10]!*v[12]!-v[11]! ^ 2)
  return result
theorem actual_bands : (tab 6 evaluate)=
    #[#[0],#[-2,-8],#[-24,152,-48],#[-48,1224,3456,1278],
      #[-72,2196,17580,25428,8592],#[-96,2882,46314,135120,139504,43510]] := by native_decide
end Jet37Source

