import Witness120
namespace PhysicalRoot120

def test (h w lo hi : Nat) (v : Array Nat) : Bool := Id.run do
  let a := h*w
  let n := 2^a
  let mut z := 0
  let mut arr := #[]
  for x in [:n] do
    let mut horizontal := 1
    for i in [:h] do
      for j in [:w] do
        let k := i*w+j
        if j+1<w then horizontal := horizontal*(if x.testBit k == x.testBit (k+1) then 61 else 39)
        if i+1<h then horizontal := horizontal*(if x.testBit k == x.testBit (k+w) then 61 else 39)
    z := z+horizontal
    arr := arr.push (horizontal*v[x]!)
  for i in [:a] do
    let prev := arr
    arr := (Array.range n).map fun x => 61*prev[x]!+39*prev[x ^^^ (2^i)]!
  let den := z*50^a
  return (Array.range n).all fun x =>
    v[x]! > 0 && lo*den*v[x]! ≤ 10^22*arr[x]! && 10^22*arr[x]! ≤ hi*den*v[x]!

theorem from_real_bonds :
    test 2 3 10223972730259391714663 10223972730259422880130 Witness120.small &&
    test 3 3 10418483799401078049677 10418483799403424979493 Witness120.square = true := by native_decide
#print axioms from_real_bonds
end PhysicalRoot120
