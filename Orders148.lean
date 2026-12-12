import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace Orders148

abbrev Edge := Nat × Nat
abbrev Support := List Edge
def roots := [44,45]
def steps (p : Nat) := [p-1,p+1,p-10,p+10]
def edge (p q : Nat) : Edge := (min p q,max p q)

-- Closed walks in the transverse lattice with the two roots identified.
-- A walk of length at most four cannot cross the 10 x 10 box boundary.
def walk (p : Nat) (s : Support) : Nat → List Support
  | 0 => if roots.contains p then [s] else []
  | k+1 => (if roots.contains p then roots else [p]).bind fun x =>
      (steps x).bind fun y =>
        walk y (if s.contains (edge x y) then s else edge x y :: s) k

def supports : List Support :=
  ([0,2,4].bind (walk 44 [])).foldl
    (fun acc s => if acc.any (fun t => t.length==s.length && s.all (fun e => t.contains e))
      then acc else s::acc) []

def subsets : Support → List Support
  | [] => [[]]
  | e::s => let rest := subsets s
            rest ++ rest.map (e::·)

def reachable (s : Support) (sites : List Nat) :=
  s.foldl (fun l (p,q) => if l.contains p || l.contains q then p::q::l else l) sites

-- Canonical edge-set code over all root-preserving relabellings.
def label (s : Support) (v : List Nat) : Nat :=
  s.foldl (fun z (p,q) => z ||| (1 <<< (2^(v.indexOf p) + 2^(v.indexOf q)))) 0

def canonical (s : Support) : Nat × Nat :=
  let sites := ((List.range 4).foldl (fun l _ => reachable s l) roots).eraseDups
  let keep := s.filter fun e => sites.contains e.1
  let perms := (sites.filter (fun x => !(roots.contains x))).permutations
  (sites.length, perms.foldl (fun a ps => min a (min (label keep (roots++ps))
    (label keep (roots.reverse++ps)))) (2^32))

def weighted : List ((Nat × Nat) × Int) := Id.run do
  let mut out := []
  for s in supports do
    for t in subsets s do
      let key := canonical t
      let sign := (-1 : Int)^(s.length-t.length)
      let old := out.find? (fun p => p.1 == key)
      let total := sign + (old.getD (key,0)).2
      out := (key,total)::out.filter (fun p => p.1 != key)
  return out.filter (fun p => p.2 != 0)

theorem geometry : supports.length=53 ∧ weighted.length=14 ∧
    (weighted.all (fun s => s.1.1 ≤ 5)) = true := by native_decide

-- Truncation in W through degree four, w = (1-u)(1-u²) W.
abbrev Jet := Array Int
abbrev Column := Array Jet
def one : Jet := #[1,0,0,0,0]
def zero : Jet := #[0,0,0,0,0]
def add (x y : Jet) : Jet := (Array.range 5).map (fun i => x[i]! + y[i]!)
def sub (x y : Jet) : Jet := (Array.range 5).map (fun i => x[i]! - y[i]!)
def mul (x y : Jet) : Jet := (Array.range 5).map fun i =>
  (List.range (i+1)).foldl (fun a j => a + x[j]!*y[i-j]!) 0
def inv (x : Jet) : Jet := Id.run do
  let mut y := one
  for i in [1:5] do
    let mut z := 0
    for j in [0:i] do z := z - y[j]!*x[i-j]!
    y := y.set! i z
  return y

def dot (x y : Column) : Jet := (List.range x.size).foldl
  (fun a i => add a (mul x[i]! y[i]!)) zero

def minus (x y : Column) (c : Jet) : Column := (Array.range x.size).map fun i =>
  sub x[i]! (mul y[i]! c)

def flip (x : Column) : Column := (Array.range x.size).map fun i => x[i ^^^ 1]!

def horizontal (u : Int) (code : Nat) (x : Column) : Column := Id.run do
  let l := (1-u)*(1-u^2)
  let mut y := x
  for e in [0:32] do
    if code &&& (1 <<< e) != 0 then
      y := (Array.range x.size).map fun i =>
        let a := y[i ^^^ (e/2)]!
        add y[i]! #[0,l*a[0]!,l*a[1]!,l*a[2]!,l*a[3]!]
  return y

-- Even spin subsets indexed by dropping bit zero, which parity determines.
def half (i : Nat) := ((List.range 4).foldl (fun a e => a + (i >>> e)%2) 1)/2

def transfer (u : Int) (k code : Nat) : Array Int := Id.run do
  let rows := Array.range (2^(k-1))
  let v := rows.map (fun i => u^(half i))
  let h := horizontal u code
  let mut x := rows.map (fun i => if i=0 then one else zero)
  -- Each step determines one new coefficient of the vacuum fixed point.
  for r in [1:5] do
    let a := h x
    x := rows.map fun i =>
      if i=0 then one else
        let y := v[i]!*a[i]![r]! - (mul x[i]! a[0]!)[r]!
        x[i]!.set! r (y/(1-v[i]!))
  let a := h x
  let eb := flip a
  let density := inv (dot x a)
  let g := mul (dot x eb) density
  let observe := (minus eb a g).map (mul density)
  let m := inv a[0]!
  let y := a.map (mul m)
  let mut p := minus (flip x) x x[1]!
  let mut out := #[]
  for _ in [0:10] do
    out := out.push (dot observe p)[4]!
    let b := h p
    let z := minus b y b[0]!
    p := rows.map fun i => if i=0 then zero else
      (mul m z[i]!).map (fun r => r*u^(half i-1))
  return out

def total (u : Int) : Array Int := weighted.foldl (fun acc s =>
  let z := transfer u s.1.1 s.1.2
  (Array.range 10).map (fun i => acc[i]! + s.2*z[i]!)) (Array.mkArray 10 0)

def formula (n : Nat) (u : Int) : Int :=
  let d := 1-u
  let a := -4*d^4-76*u*d^3-340*u^2*d^2-528*u^3*d-264*u^4
  let b := 36*d^4+188*u*d^3+300*u^2*d^2+144*u^3*d
  let c := 166*d^4+308*u*d^3+168*u^2*d^2
  let e := 238*d^4+140*u*d^3
  (1-u^2)^4*(a+b*n+c*n.choose 2+e*n.choose 3+112*d^4*n.choose 4+24*u^(n+2))

def diagnostic : Bool := (List.range 22).all fun j =>
  let u := (j : Int)+2
  total u == (Array.range 10).map (fun n => formula n u)

theorem fourth_order_grid : diagnostic=true := by native_decide

#print axioms geometry
#print axioms fourth_order_grid
end Orders148
namespace Orders148

def twoChildren (p q : Nat) : List (Nat × Nat) :=
  let choices := (steps p).filter (· != q)
  choices.bind fun i => (choices.filter (fun j => i<j)).map (i,·)

def siteMask (v : List Nat) := v.foldl (fun m j => m ||| 2^j) 0
def twoStars : List Nat := (twoChildren 44 45).bind fun (i,j) =>
  (twoChildren 45 44).map fun (k,l) => siteMask [44,45,i,j,k,l]
def nestedStars : List Nat := [(44,45),(45,44)].bind fun (p,q) =>
  let choices := (steps p).filter (· != q)
  choices.bind fun i =>
    (choices.filter (· != i)).bind fun j =>
      (twoChildren i p).map fun (k,l) => siteMask [p,q,i,j,k,l]

theorem cubic_six_sites :
    twoStars.length=9 ∧ nestedStars.length=36 ∧ (twoStars++nestedStars).Nodup ∧
    ((twoStars++nestedStars).all fun s =>
      ((List.range 100).filter s.testBit).length == 6) = true := by native_decide

-- Both terms expressed with common denominator (1-u)^8 (1+u)^4.
theorem sum_squares (u : Int) :
    9 * (4*u^2*(1+u)^2)^2 + 36 * (4*u^3)^2 =
    144*u^4*(1+4*u+10*u^2+4*u^3+u^4) := by ring

#print axioms cubic_six_sites
#print axioms sum_squares
end Orders148
