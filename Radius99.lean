import Mathlib.Tactic.Ring
namespace Radius99
-- Coefficients of exact univariate integer polynomials in r=x², low to high.
abbrev P := List Int
def add : P → P → P
 | [], b => b
 | a, [] => a
 | a::as,b::bs => (a+b)::add as bs
def scale (n : Int) (a : P) := a.map (n*·)
def mul : P → P → P
 | [], _ => []
 | a::as,b => if b.isEmpty then [] else add (scale a b) (0::mul as b)
def pow (p : P) : Nat → P
 | 0 => [1]
 | n+1 => mul p (pow p n)
def mon (i : Nat) : P := List.replicate i 0 ++ [1]
def same (a b : P) : Bool := (add a (scale (-1) b)).all (·==0)
def sum (ps : List P) := ps.foldl add []
def tab {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn (fun i : Fin n => f i.val)
def ij (a b : Nat) := 3*a+b
def box (a b : Nat) := (List.range (a+1)).bind fun i => (List.range (b+1)).map fun j => (i,j)
def deg (s : Nat) := ((List.range 4).filter fun i => s.testBit i).length
def masks (d e f : Nat) := if d=0 then [0] else if d=1 then [e,f] else [e ^^^ f]
def h (a b : Nat) := (masks a 3 12).bind fun i => (masks b 5 10).map fun j => i ^^^ j
def cost (a b : Nat) := pow [1,-1] (a+b)
abbrev J := Array P
abbrev Vec := Array (Array P)
def arr (f : Nat → Nat → P) : J := tab 9 fun i => f (i/3) (i%3)
def vec (f : Nat → Nat → Nat → P) : Vec := tab 9 fun i => tab 16 (f (i/3) (i%3))
def get (v : Vec) (a b i : Nat) := (v[ij a b]!)[i]!
def qmul (f g : J) : J := arr fun a b => sum ((box a b).map fun (i,j) =>
  mul f[ij i j]! g[ij (a-i) (b-j)]!)
def act (p : Vec) : Vec := vec fun a b s =>
  sum ((box a b).map fun (i,j) => mul (cost i j) (sum ((h i j).map fun e =>
    let t:=s ^^^ e
    mul (mon (deg t/2)) (get p (a-i) (b-j) t))))
-- Both even D and odd D/x are r^floor(|S|/2).
def vv (a b s : Nat) : P := match a,b with
 | 0,0 => if s=0 then [1] else []
 | 1,0 => if s=3 ∨ s=12 then [1] else []
 | 0,1 => if s=5 ∨ s=10 then [1] else []
 | 2,0 | 0,2 => if s=15 then [1] else []
 | 1,1 => if s=6 ∨ s=9 then [2,2] else []
 | 1,2 => if s=3 ∨ s=12 then [1,5,1] else []
 | 2,1 => if s=5 ∨ s=10 then [1,5,1] else []
 | 2,2 => if s=15 then [0,12] else []
 | _,_ => []
def v := vec vv
def eigval : J := arr fun a b =>
 if a=0 ∧ b=0 then [1] else if a+b=2 ∧ a≠b then [0,2,-2]
 else if a=2 ∧ b=2 then mul [1,-1] [1,13,17,-3] else []
def checkEigen := Id.run do
 let mv:=act v
 return (List.range 9).all fun k => (List.range 16).all fun s =>
  let a:=k/3; let b:=k%3
  same (get mv a b s) (sum ((box a b).map fun (i,j) => mul eigval[ij i j]! (vv (a-i) (b-j) s)))
theorem true_eigen : checkEigen=true := by native_decide
def inner (f g : Vec) : J := arr fun a b =>
 sum ((box a b).map fun (i,j) => sum ((List.range 16).map fun s => mul (get f i j s) (get g (a-i) (b-j) s)))
def inv (f : J) : J := Id.run do
 let mut q:=Array.mkArray 9 ([]:P)
 for k in List.range 9 do
  let a:=k/3; let b:=k%3
  let terms:=((box a b).drop 1).map fun (i,j) => mul f[ij i j]! q[ij (a-i) (b-j)]!
  q:=q.set! k (if k=0 then [1] else scale (-1) (sum terms))
 return q
def flip (f : Vec) := vec fun a b s => get f a b (s ^^^ 1)
def fseq : Array P := Id.run do
 let w:=vec fun a b s => mul (mon (deg s/2)) (vv a b s)
 let left:=flip w
 let mut u:=flip v
 let mut q:=inv (inner w v)
 let il:=inv eigval
 let mut out:=#[]
 for _ in List.range 10 do
  out:=out.push (scale 4 ((qmul q (inner left u))[8]!))
  u:=act u
  q:=qmul q il
 return out
-- Claimed rational numerator divided by 8u and denominator in u, both in Z[r].
def numer : List P := [[4,13,4],[-2,-45,-30,-7],[1,27,70,27,1],[0,-7,-30,-45,-2],[0,0,4,13,4]]
def denom : List P := [[1],[-5,-1],[10,5],[-10,-10],[5,10],[-1,-5],[0,1]]
def verify := Id.run do
 let out:=fseq
 return (List.range 10).all fun d =>
  let lhs:=sum (((List.range (min (d+1) 7))).map fun i => mul (denom.getD i []) out[d-i]!)
  let rhs:=if d=0 then [] else mul [8,-8] (numer.getD (d-1) [])
  same lhs rhs
theorem true_distances : verify=true := by native_decide
-- Actual normalized odd vectors at the centered spin. The annihilator acts before the endpoint readout.
def scalarMul (q : J) (p : Vec) := vec fun a b s => sum ((box a b).map fun (i,j) =>
  mul q[ij i j]! (get p (a-i) (b-j) s))
def coeff5 : List Int := [1,-5,10,-10,5,-1]
def charCoeff (i : Nat) := sum ((List.range 6).map fun j =>
  if i≤j+5 ∧ j≤i then scale ((coeff5.getD (i-j) 0)*(coeff5.getD j 0)) (mon j) else [])
def annihilates := Id.run do
 let mut u:=flip v
 let mut vs:=#[u]
 let il:=inv eigval
 for _ in List.range 10 do
  u:=scalarMul il (act u)
  vs:=vs.push u
 return (List.range 9).all fun k => (List.range 16).all fun s =>
  same (sum ((List.range 11).map fun j =>
    mul (charCoeff j) (get vs[10-j]! (k/3) (k%3) s))) []
theorem true_vector_annihilator : annihilates=true := by native_decide
-- Both poles survive as identities of integer polynomials.
theorem order_five (r : ℚ) :
 (4*r^2+13*r+4)-(7*r^3+30*r^2+45*r+2)+(r^4+27*r^3+70*r^2+27*r+1)-
   (2*r^4+45*r^3+30*r^2+7*r)+r^2*(4*r^2+13*r+4)=3*(1-r)^4 := by ring
theorem order_one (r : ℚ) :
 (4*r^2+13*r+4)*r^4-(7*r^3+30*r^2+45*r+2)*r^3+(r^4+27*r^3+70*r^2+27*r+1)*r^2-
   (2*r^4+45*r^3+30*r^2+7*r)*r+r^2*(4*r^2+13*r+4)= -(2*r^2*(r-1)^4) := by ring
end Radius99





