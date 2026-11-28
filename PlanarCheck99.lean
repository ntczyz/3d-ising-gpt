import Mathlib.Algebra.BigOperators.Ring.List
namespace PlanarCheck99
abbrev M := Array (Array Int)
abbrev V := Array Int
def tab {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn (fun i : Fin n => f i.val)
def mat (n : Nat) (f : Nat → Nat → Int) : M := tab n fun i => tab n (f i)
def e (a : M) (i j : Nat) := (a[i]!)[j]!
def mm (a b : M) := mat 4 fun i j => ((List.range 4).map fun k => e a i k*e b k j).sum
def plus (a b : M) := mat 4 fun i j => e a i j+e b i j
def mpow (a : M) : Nat → M
 | 0 => mat 4 fun i j => if i=j then 1 else 0
 | n+1 => mm a (mpow a n)
def siz (s : Nat) := ((List.range 4).filter fun i => s.testBit i).length
def sign (s m : Nat) : Int := if siz (s &&& m)%2=0 then 1 else -1
def cfg := List.range 16
def parity (k : Nat) := cfg.filter fun s => siz s=k
def den (t : V) (s : Nat) := (([3,12,5,10] : List Nat).enum.map fun (j,b) => 8 + t[j]! * sign s b).prod
def plane (p : V) := tab 16 fun m => (cfg.map fun s => p[s]! * sign s m).sum
def G (c : V) := mat 4 fun i j => c[(2^i) ^^^ (2^j)]!
def S (c : V) := ((parity 2).map fun t => c[t]! ^ 2).sum
def Jc (c : V) := mat 4 fun i j => c[0]! * ((parity 2).map fun t =>
 c[t]! * c[t ^^^ (2^i) ^^^ (2^j)]!).sum - S c * c[(2^i) ^^^ (2^j)]!
def W (c : V) := mat 4 fun i j => c[0]! ^ 2*((parity 3).map fun t =>
 c[t ^^^ (2^i)]! * c[t ^^^ (2^j)]!).sum-S c * e (mm (G c) (G c)) i j
def pred (c : V) (d : Nat) :=
 let g:=G c
 let a:=Jc c
 let w:=W c
 let gd:=mpow g d
 (List.range d).foldl (fun b j => plus b (mm (mm (mpow g j) w) (mpow g (d-1-j))))
   (plus (mm a gd) (mm gd a))
def vertical (p : V) := tab 5 fun k => mat 16 fun s t =>
 p[s]! * ((parity k).map fun m => sign (s ^^^ t) m).sum
def physical (p : V) (kern : Array M) (d i j : Nat) : V := Id.run do
 let cap:=d+2
 let mut a:=tab (cap+1) fun k => if k=0 then p else Array.mkArray 16 (0:Int)
 for h in List.range (d+2) do
  let site:=if h=0 then i else if h=d then j else 0
  let last:=a
  a:=tab (cap+1) fun k => tab 16 fun s => sign s site*
    ((List.range (min 4 k+1)).map fun t => (cfg.map fun r =>
      e kern[t]! s r * e last (k-t) r).sum).sum
 return a.map fun v => v.toList.sum
def check (ks : V) (d : Nat) : Bool := Id.run do
 let p:=tab 16 (den ks)
 let c:=plane p
 let kern:=vertical p
 let q:=c[0]!
 let dnm:=physical p kern d 0 0
 let gg:=mpow (G c) (d+1)
 let fb:=pred c d
 if dnm[0]! != q^(d+3) || dnm[1]! != 0 then return false
 return (List.range 4).all fun i => (List.range 4).all fun j =>
  let a:=physical p kern d (2^i) (2^j)
  ((List.range d).all fun k => a[k]! == 0) && (a[d+1]! == 0) &&
    (a[d]! == q^2*e gg i j) &&
    (a[d+2]! * dnm[0]! - a[d]! * dnm[2]! == e fb i j*dnm[0]!)
theorem cubic_stacks : [1,2,3].all (fun d => check #[1,1,2,2] d && check #[1,2,3,4] d)=true := by
 native_decide
theorem noncommute :
 let c:=plane (tab 16 (den #[1,2,3,4]))
 mm (G c) (Jc c) ≠ mm (Jc c) (G c) := by native_decide
end PlanarCheck99

