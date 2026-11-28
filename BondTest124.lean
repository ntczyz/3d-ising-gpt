import Mathlib.Data.Rat.Lemmas
namespace BondTest124
abbrev Mat := Nat → Nat → Rat
def det (m : Mat) : List Nat → List Nat → Rat
  | [], _ => 1
  | i::r,c => (c.enum.map (fun (j,k) =>
      (if j%2==0 then (1:Rat) else -1)*m i k*det m r (c.erase k))).foldl (·+·) 0

def spin (x i : Nat) : Rat := if x.testBit i then -1 else 1
def weight (x y : Rat) (s : Nat) : Rat :=
  let bond := fun i j k => 1+k*spin s i*spin s j
  bond 0 1 x*bond 2 3 x*bond 0 2 y*bond 1 3 y
def reps := #[0,1,3,5,6]
def orbit (s : Nat) := if s==0 || s==15 then 0 else if s==3 || s==12 then 2
  else if s==5 || s==10 then 3 else if s==6 || s==9 then 4 else 1

def char (x y w Y : Rat) : Rat := Id.run do
  let rows := List.range 5
  let states := Array.range 16
  let sum := (states.map (weight x y)).foldl (·+·) 0
  let M : Mat := fun i j => (if i==j then Y else (0:Rat)) -
    ((states.filter (fun s => orbit s==j)).map (fun s =>
      weight x y s*((Array.range 4).map (fun l => 1+w*spin s l*spin reps[i]! l)).foldl (·*·) 1)).foldl (·+·) 0/(sum*w^2)
  return det M rows rows

def factored (x y w Y : Rat) : Rat := Id.run do
  let den := 1+x^2*y^2
  let g := #[x*(1+y^2)/den,y*(1+x^2)/den,2*x*y/den]
  let k := (x^2+y^2)/den
  let h := 1-k
  let M : Mat := fun i j =>
    (if i==j then Y-1-k else -2*g[3-i-j]!) + 2*g[i]!*g[j]!
  let rows := List.range 3
  let D := det M rows rows
  let N := (rows.map (fun j => (rows.map (fun i =>
    2*g[i]!*g[j]!*(if (i+j)%2==0 then (1:Rat) else -1)*
      det M (rows.erase i) (rows.erase j))).foldl (·+·) 0)).foldl (·+·) 0
  return (Y^2-h^2-Y*(w^2+1/w^2)+2*h)*D-(Y^2-h^2)*N

def cert (x y w : Rat) : Bool :=
  ((List.range 6).all fun i => char x y w (i:Rat) == factored x y w (i:Rat)) &&
    char x y w (1-(x^2+y^2)/(1+x^2*y^2)) == 0

theorem actual_cuboids :
    cert (1/5) (1/3) (2/5) && cert (2/7) (3/8) (4/9) &&
      cert (11/50) (11/50) (11/50) = true := by native_decide
#print axioms actual_cuboids
end BondTest124
