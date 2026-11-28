import Square115
namespace SquarePhysical115
open Square115

def longitudinal (q : Int) (a : Array Int) := Id.run do
  let mut v := a
  for j in [:16] do
    let bit := 2^j
    for z in [:32768] do
      let x := (z/bit)*(2*bit)+z%bit
      let y := x+bit
      let l := v[x]!
      let r := v[y]!
      v := (v.set! x (l+q*r)).set! y (r+q*l)
  return v

def identityAt (a : Array Int) (k : Nat) (q : Int) :=
  longitudinal q a == a.map (fun z => z*((1+q)^(16-k)*(1-q)^k))

def samples : Bool := Id.run do
  let a := extend SquareWitness115.plus
  let b := extend SquareWitness115.center
  let c := jact a
  for n in [:17] do
    let q := (n:Int)-8
    if !(identityAt a 6 q && identityAt b 8 q && identityAt c 10 q) then return false
  return true

theorem real_bond_samples : samples = true := by native_decide
#print axioms real_bond_samples
end SquarePhysical115
