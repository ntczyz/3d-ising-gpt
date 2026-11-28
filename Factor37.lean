import Coefficients37
import Level36
namespace Factor37
abbrev Term := Nat × Nat × Int
def terms (a : Array (Array Int)) : List Term := a.toList.enum.bind fun (i,r) =>
  r.toList.enum.filterMap fun (j,c) => if c=0 then none else some (i,j,c)
def times (a b : List Term) : List Term := a.bind fun (i,j,c) =>
  b.map fun (k,l,d) => (i+k,j+l,c*d)
def cf (p : List Term) (i j : Nat) : Int :=
  (p.map fun (a,b,c) => if a=i ∧ b=j then c else 0).sum
def compact (p : List Term) (n m : Nat) : List Term :=
  (List.range (n+1)).bind fun i => (List.range (m+1)).filterMap fun j =>
    let c:=cf p i j
    if c=0 then none else some (i,j,c)
def D : List Term := [(0,0,1),(1,0,-1),(1,1,-2),(2,1,-1),(2,2,-2),(3,3,1)]
def U : List Term := [(0,0,1),(1,1,-1)]
def pw (p : List Term) : Nat → List Term
  | 0 => [(0,0,1)]
  | n+1 => compact (times p (pw p n)) (3*(n+1)) (3*(n+1))
def q := compact (times (pw D 4) (pw U 3)) 15 15
def res (p : List Term) (a : Array (Array Int)) (n j : Nat) : Int :=
  (p.map fun (w,k,c) => if w≤n ∧ k≤j then c*((a[n-w]!).getD (j-k) 0) else 0).sum
-- Q*F agrees with the proposed N through 33. The common L^7 bound gives
-- deg_z (L^7*F) ≤33; multiplying N by L^7/Q has degree at most 30.
def finiteCheck := Id.run do
  let p:=q
  let input:=Coefficients37.actual
  let num:=Coefficients37.numerator
  return input.size==34 && num.size==18 &&
    (List.range 34).all (fun w => input[w]!.size==w+1 &&
      (List.range (w+1)).all fun j => res p input w j == (num.getD w #[]).getD j 0) &&
    (terms num).all fun (w,j,_) => j≤w
theorem numerator_from_moments : finiteCheck=true := by native_decide
-- Clear x(1+x)^2; the polynomial identity proves all three coefficients at the new pole.
def residueCheck := Id.run do
  let b : List Term := [(0,1,1),(0,2,2),(0,3,1)]
  let first : List Term := [(0,0,32),(0,1,64),(0,2,32)]
  let second : List Term := [(0,0,-56),(0,1,-192),(0,2,-136)]
  let third : List Term := [(0,0,24),(0,1,128),(0,2,336)]
  let left:=times b (terms Coefficients37.numerator)
  let poly:=compact (first++times second U++times third (pw U 2)) 2 4
  let right:=times (pw D 4) poly++times (pw U 3) (terms Coefficients37.remainder)
  let covers := (left++right).all fun (w,j,_) => w≤20 && j≤23
  return covers && ((List.range 21).all fun i =>
    (List.range 24).all fun j => cf left i j==cf right i j)
theorem new_pole : residueCheck=true := by native_decide
-- There are r active stationary stretches and s columns hung up by sparse edges.
theorem degree_bound (r s dense sparse : Nat) (start : 1≤r)
    (sep : r≤dense+sparse+1) (hanging : s≤sparse) (budget : dense+sparse≤6) :
    r≤7 ∧ (r+s-1)+3*r+4*(7-r)≤33 := by omega
def bzN : Array Int := #[-6,-2,24,50,17,-26,-33,-7,7,-16,29,38,45,21,6]
def bzQ : Array Int := #[1,-45,-2,-2,-44,40,-16,35,49,-14,29,11,-8,-48,-35,32,15]
def specializeOne (p : List Term) (n : Nat) :=
  ((p.map fun (w,_,c) => if w=n then c else 0).sum : Int)
def bezCheck := Id.run do
  let p:=terms Coefficients37.numerator
  let den:=q
  return (List.range 32).all fun n =>
    ((List.range (n+1)).map (fun i =>
      (bzN.getD i 0)*specializeOne p (n-i)+(bzQ.getD i 0)*specializeOne den (n-i))).sum % 101
      == (if n=0 then 1 else 0)
theorem specialized_bezout : bezCheck=true := by native_decide
end Factor37

