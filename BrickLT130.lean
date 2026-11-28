import Mathlib.Data.Real.Basic
namespace BrickLT130
def rowCost (b c s : Nat) := Id.run do
  let mut d := 0
  for y in [:b] do
    for z in [:c] do
      let i := y*c+z
      let bit := s.testBit i
      if y+1<b && bit != s.testBit (i+c) then d := d+1
      if z+1<c && bit != s.testBit (i+1) then d := d+1
      if bit then
        d := d + (if y=0 then 1 else 0) + (if y+1=b then 1 else 0)
          + (if z=0 then 1 else 0) + (if z+1=c then 1 else 0)
  return d

def box (p a b c : Nat) : Array Int := Id.run do
  let area := b*c
  let n := 2^area
  let bits := a*area+1
  let mask := 2^((p+1)*bits)-1
  let cap := (Array.range n).map fun s => ((List.range area).filter s.testBit).length
  let row := (Array.range n).map (rowCost b c)
  let mut f := (Array.range n).map fun s => (1 <<< ((row[s]!+cap[s]!)*bits)) &&& mask
  for _ in [:a-1] do
    for i in [:area] do
      let h := 2^i
      for j in [:n/(2*h)] do
        for l in [:h] do
          let k := 2*h*j+l
          let x := f[k]!
          let y := f[k+h]!
          f := f.set! k ((x+(y <<< bits)) &&& mask)
          f := f.set! (k+h) ((y+(x <<< bits)) &&& mask)
    for i in [:n] do
      f := f.set! i ((f[i]! <<< (bits*row[i]!)) &&& mask)
  let mut packed := 0
  for i in [:n] do packed := (packed+(f[i]! <<< (bits*cap[i]!))) &&& mask
  let z : Array Int := (Array.range (p+1)).map fun i => ((packed >>> (i*bits)) &&& (2^bits-1) : Nat)
  let mut energy := #[]
  for i in [:p+1] do
    let mut v : Int := 2*(i:Int)*z[i]!
    for j in [:i] do v := v-z[j+1]!*energy[i-1-j]!
    energy := energy.push v
  return energy

def coefficients (p : Nat) : Array Int := Id.run do
  let h := (p+6)/4
  let coeff : Array Int := #[1,-5,10,-10,5,-1]
  let mut out := Array.mkArray (p+1) (0:Int)
  for i in [:h] do
    let a := i+1
    for j in [:a] do
      let b := j+1
      for k in [:b] do
        let c := k+1
        if a+b+c≤h && h-(a+b+c)<6 then
          let mult : Int := if a=c then 1 else if a=b || b=c then 3 else 6
          let e := box p a b c
          for n in [:p+1] do out := out.set! n (out[n]!+coeff[h-(a+b+c)]!*mult*e[n]!)
  return out

def expected : Array Int :=
  #[0,0,0,0,0,0,4,0,0,0,20,0,-28,0,140,0,-352,0,1252,0,-3740,0,12452,0,-39388,
    0,129740,0,-420644,0,1387864,0,-4560096,0,15113000,0,-50081620,0,166777972,
    0,-556063020,0,1859921144,0,-6230691940,0,20920867620,0,-70354044348]

theorem exact_table : coefficients 48 = expected.map (fun x => 3*x) := by native_decide
end BrickLT130

