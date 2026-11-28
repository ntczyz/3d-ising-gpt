import Mathlib.Tactic.LinearCombination
import Obstruction40
namespace Structure129
open Obstruction40
abbrev add := plus
abbrev mul := times
def scale (n : Int) (p : P) := p.map (n*·)
def diff (a b : P) := add a (scale (-1) b)
def powA : Nat → P
| 0 => [1]
| n+1 => mul [1,1] (powA n)
def floorEdges : List (Nat × Nat) := [(0,3),(1,4),(2,5),(0,1),(1,2),(3,4),(4,5)]
def floorCount (i : Nat) := (floorEdges.filter fun e => i.testBit e.1 == i.testBit e.2).length
def agree (s t : Nat) := ((List.range 6).filter fun i => s.testBit i == t.testBit i).length
def aggregate (ps : List P) := ps.foldr plus []
def A (i j : Nat) := let t:=i+8*j
  aggregate ((List.range 64).map fun s => powA (floorCount s + floorCount t + agree s t))
def sgn (i j : Nat) : Int := if (((List.range 3).filter i.testBit).length+
  ((List.range 3).filter j.testBit).length)%2==0 then 1 else -1
def matrix := Id.run do
  let a := (Array.range 8).map fun i => (Array.range 8).map fun j => A i j
  return (Array.range 8).map fun i => (Array.range 8).map fun j =>
    aggregate ((List.range 8).map fun k => scale (sgn k j) (mul (a[i]!)[k]! (a[k ^^^ 2]!)[j ^^^ 2]!))
def trim (a : P) := (a.reverse.dropWhile (· == 0)).reverse
def testConserve := Id.run do
  let m:=matrix
  return (List.range 8).all fun i => (List.range 8).all fun j =>
    (i.testBit 1 == j.testBit 1 || (trim (m[i]!)[j]!).isEmpty)
theorem central_conservation : testConserve=true := by native_decide

def traceData := Id.run do
  let m:=matrix
  let b (i j : Nat) := (m[i]!)[j]!
  -- Fixed central spin 0. Order the symmetric basis by rows 0,1,5,
  -- merging columns 1,4 with equal amplitudes.
  let e (i j : Nat) :=
    let r:= ([0,1,5] : List Nat).getD i 0
    if j==1 then add (b r 1) (b r 4) else b r (if j==0 then 0 else 5)
  let g:=diff (b 1 1) (b 1 4)
  let minor (i j k l : Nat) := diff (mul (e i k) (e j l)) (mul (e i l) (e j k))
  let s:=aggregate [e 0 0,e 1 1,e 2 2]
  let t:=aggregate [minor 0 1 0 1,minor 0 2 0 2,minor 1 2 1 2]
  let d:=aggregate [mul (e 0 0) (minor 1 2 1 2),scale (-1) (mul (e 0 1) (minor 1 2 0 2)),mul (e 0 2) (minor 1 2 0 1)]
  return (s,t,d,g)

def discriminant (s t d : P) := aggregate
  [mul (mul s s) (mul t t),scale (-4) (mul t (mul t t)),
   scale (-4) (mul (mul s (mul s s)) d),scale (-27) (mul d d),scale 18 (mul (mul s t) d)]
def atG (s t d g : P) := aggregate [mul g (mul g g),scale (-1) (mul s (mul g g)),mul t g,scale (-1) d]
def witnesses := let (s,t,d,g):=traceData
  (discriminant s t d,atG s t d g)
def pos (p : P) := p.all (fun a => decide (0≤a)) && p.any (fun a => decide (0<a))
theorem certificates : pos witnesses.1=true ∧ pos witnesses.2=true := by native_decide
theorem positive (p : P) (u : ℝ) (hu : 0<u) (h : pos p = true) : 0<val u p := by
  unfold pos at h
  simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  exact val_pos p u hu h.1 h.2
theorem all_temperatures (u : ℝ) (hu : 0<u) :
    0<val u witnesses.1 ∧ 0<val u witnesses.2 :=
  ⟨positive _ _ hu certificates.1,positive _ _ hu certificates.2⟩

theorem evalA (u : ℝ) (n : Nat) : val u (powA n)=(1+u)^n := by
  induction n with
  | zero => simp [powA,val]
  | succ n ih => simp [powA,mul,val_times,val,ih,pow_succ,mul_comm]
theorem evSum (u : ℝ) (ps : List P) : val u (aggregate ps)=(ps.map (val u)).sum := by
  induction ps with
  | nil => simp [aggregate,val]
  | cons p ps ih => simp [aggregate,val_plus] at *; exact ih
theorem physical_A (u : ℝ) (i j : Nat) :
    val u (A i j)=((List.range 64).map fun s =>
      (1+u)^(floorCount s+floorCount (i+8*j)+agree s (i+8*j))).sum := by
  simp [A,evSum,List.map_map,Function.comp_def,evalA]

theorem evscale (u : ℝ) (k : Int) (p : P) : val u (scale k p)=k*val u p := val_scale u k p
theorem evaluate_witnesses (u : ℝ) (s t d g : P) :
    val u (discriminant s t d) = (val u s)^2*(val u t)^2 - 4*(val u t)^3 -
      4*(val u s)^3*(val u d) - 27*(val u d)^2 + 18*val u s*val u t*val u d ∧
    val u (atG s t d g) = (val u g)^3 - val u s*(val u g)^2 + val u t*val u g-val u d := by
  constructor <;> simp [discriminant,atG,aggregate,val_plus,mul,evscale,val_times,val] <;> ring
-- Vanishing of the discriminant if a cubic and its derivative share a root.
theorem multiple_root {F : Type} [Field F] (s t d r : F)
    (hp : r^3-s*r^2+t*r-d=0) (hder : 3*r^2-2*s*r+t=0) :
    s^2*t^2-4*t^3-4*s^3*d-27*d^2+18*s*t*d=0 := by
  have ht : t=2*s*r-3*r^2 := by linear_combination hder
  have hd : d=r^3-s*r^2+t*r := by linear_combination -hp
  rw [hd,ht]
  ring

def rev (s : Nat) := (s%2)*4+(s%4/2)*2+s/4
def testSymmetry := Id.run do
  let m:=matrix
  return (List.range 8).all fun i => (List.range 8).all fun j =>
    trim (m[i]!)[j]! == trim (m[7-i]!)[7-j]! &&
    trim (m[i]!)[j]! == trim (m[rev i]!)[rev j]!
theorem symmetries : testSymmetry=true := by native_decide
end Structure129


