import DefectData119
namespace DefectCheck119
open DefectData119
abbrev Series := Array (Array Rat)
def spin (x j : Nat) : Rat := if x.testBit j then -1 else 1
def opp (x : Nat) := x.testBit 0 != x.testBit 1
def h0 (x : Nat) : Rat := if opp x then 4/5 else 1
def site (x y j : Nat) : Rat := if x.testBit j == y.testBit j then 3/2 else 1/2
def dimer (x y : Nat) : Rat := site x y 0*site x y 1*
    (if opp y then (25/52:Rat) else 1)*h0 y/h0 x/(40/13)
def trans (w x y : Nat) : Rat := ((Array.range w).map fun i =>
  dimer ((x >>> (2*i))%4) ((y >>> (2*i))%4)).foldl (·*·) 1
def edges (w x : Nat) : Array Rat := Id.run do
  let mut v : Array Rat := #[1,0,0,0,0]
  for j in [:2*w-2] do
    let s := spin x j*spin x (j+2)
    v := (Array.range 5).map fun i => v[i]! + (if i==0 then (0:Rat) else s*v[i-1]!)
  return v

def evolution (w n : Nat) (v : Series) := Id.run do
  let size := 4^w
  let src := (Array.range size).map fun y =>
    ((Array.range (n+1)).map fun j => (edges w y)[j]!*v[n-j]![y]!).foldl (·+·) 0
  return (Array.range size).map fun x =>
    ((Array.range size).map fun y => trans w x y*src[y]!).foldl (·+·) 0

def scaled (l : Array Rat) (v : Series) (n x : Nat) : Rat :=
  ((Array.range (n+1)).map fun i => l[i]!*v[n-i]![x]!).foldl (·+·) 0

def perron (w n : Nat) (l : Array Rat) (v : Series) :=
  (Array.range (n+1)).all fun k => evolution w k v ==
      (Array.range (4^w)).map (scaled l v k)

def resolvent (a s : Rat) (g u : Series) := (Array.range 4).all fun k => Id.run do
  let m := evolution 2 k g
  return (Array.range 16).all fun x =>
    let obs := (spin x 2+s*spin x 3)/2
    scaled lam[0]! g k x == a*m[x]! + obs*scaled lam[0]! f k x &&
      g[k]![x]! == ((Array.range (k+1)).map fun j => f[j]![x]!*u[k-j]![x]!).foldl (·+·) 0

def logCheck := (Array.range 4).all fun j => (Array.range 64).all fun x =>
  let k := j+1
  (k:Rat)*full[k]![x]! == ((Array.range k).map fun t =>
    ((t+1:Nat):Rat)*logFull[t+1]![x]!*full[k-1-t]![x]!).foldl (·+·) 0

def coeff (v : Array Rat) (j : Nat) : Rat :=
  ((Array.range v.size).map fun x => spin x 0*spin x j*v[x]!).foldl (·+·) 0/(v.size:Rat)
def side (v : Series) : Rat := ((Array.range 16).map fun x =>
  spin x 0*v[3]![x]!).foldl (·+·) 0/16

theorem physical : perron 2 3 lam[0]! f && perron 3 4 eig[0]! full && logCheck = true := by native_decide
theorem blocks : resolvent (13/20) 1 plus plusQuotient &&
    resolvent (5/16) (-1) minus minusQuotient = true := by native_decide
theorem assembly :
    coeff logFull[4]! 4 = 2*(side plusQuotient+side minusQuotient) ∧
    coeff logFull[4]! 5 = 2*(side plusQuotient-side minusQuotient) ∧
    coeff logFull[4]! 4 = -893273365229010209366676271652000/207343527778274314699953218724417 ∧
    coeff logFull[4]! 5 = -1568523592994137426618262081194400/391648885803407038877689413146121 := by native_decide
#print axioms physical
#print axioms blocks
#print axioms assembly
end DefectCheck119

