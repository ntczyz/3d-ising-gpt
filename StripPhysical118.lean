import StripCertificate118
namespace StripPhysical118
open StripCertificate118
def sg (x : Nat) (j : Nat) : Rat := if x.testBit j then -1 else 1
def oddCol (x : Nat) := x.testBit 0 != x.testBit 1
def right (x : Nat) : Rat := if oddCol x then 4/5 else 1
def dimer (x y : Nat) : Rat :=
  let δ0 : Rat := if x.testBit 0 == y.testBit 0 then 3/2 else 1/2
  let δ1 : Rat := if x.testBit 1 == y.testBit 1 then 3/2 else 1/2
  δ0*δ1*(if oddCol y then (25/52:Rat) else 1)*right y/right x/(40/13)
def row (x y : Nat) : Rat := dimer (x/16) (y/16) * dimer (x/4%4) (y/4%4) * dimer (x%4) (y%4)
def marks (x : Nat) : Array Rat := #[sg x 0*sg x 2,sg x 1*sg x 3,sg x 2*sg x 4,sg x 3*sg x 5]
def h1 (x : Nat) := (marks x).foldl (·+·) 0
def h2 (x : Nat) := ((h1 x)^2-4)/2

def check := (Array.range 64).all fun x => Id.run do
  let mut c1 : Rat := 0
  let mut c2 : Rat := 0
  for y in [:64] do
    c1 := c1+row x y*(h1 y+first[y]!)
    c2 := c2+row x y*(h2 y+h1 y*first[y]!+second[y]!)
  return c1==first[x]!+eig[1]! && c2==second[x]!+eig[1]!*first[x]!+eig[2]!

def observed (j : Nat) : Rat := ((Array.range 64).map fun x =>
  sg x 4*sg x j*(second[x]!-(first[x]!)^2/2)).foldl (·+·) 0 /64

def channel (a b p : Rat) : Rat :=
  let A := a*a/(1-a*a)
  let B := b*a/(1-b*a)
  let Z := a*(a*b*a)/(1-a*(a*b*a))
  p*(a*a/(1-a*a)^2+A^2)+(1/2-p)*(B*A+(A-B)*Z)-A^2/2

theorem true_perron_equations : check=true := by native_decide
theorem exact_channels :
    let u := channel (13/20) (5/16) (13/17)
    let v := channel (5/16) (13/20) (4/17)
    observed 0 = u+v ∧ observed 1 = u-v ∧
    observed 0 = 2408491627600/2228288818833 ∧ observed 1 = 251944386000/247587646537 := by native_decide
#print axioms true_perron_equations
#print axioms exact_channels
end StripPhysical118
