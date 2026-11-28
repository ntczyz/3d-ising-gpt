import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace CausalClosure18

theorem weightedSource {Ω : Type*} [Fintype Ω] (w s e : Ω → ℝ) (t : ℝ) :
    (∑ a, (w a*(1+t*e a))*s a) =
    (∑ a, w a*s a) + t*(∑ a, w a*(s a*e a)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem sourceInsert (s u z e t : ℝ) (hz : z ≠ 0) (he : z+t*e ≠ 0) :
    (s+t*u)/(z+t*e) = (s/z+t*(u/z))/(1+t*(e/z)) := by
  field_simp

theorem jointInsert (x y d t : ℝ) (h : 1+t*x ≠ 0) :
    (1+t*x)*(1+t*((y+t*d)/(1+t*x))) = 1+t*(x+y)+t^2*d := by
  field_simp
  ring

-- A single vertical free spin transmits its odd source with multiplier t.
theorem verticalOdd (a b t : ℝ) :
    ((1+t)*a+(1-t)*b)-((1-t)*a+(1+t)*b)=2*t*(a-b) := by ring
theorem verticalEven (a b t : ℝ) :
    ((1+t)*a+(1-t)*b)+((1-t)*a+(1+t)*b)=2*(a+b) := by ring

abbrev Bond := Nat × Nat
def flat (w : Nat) : List Bond :=
  ((List.range (2*w)).filter (fun i => i%w+1<w)).map (fun i => (i,i+1)) ++
  (List.range w).map (fun i => (i,i+w))
def tgt (w x : Nat) (y : Bool) : Bond := (2*w+x,2*w+x+(if y then w else 1))
def graph (w x : Nat) (y deep : Bool) : List Bond := Id.run do
  let n:=2*w
  let top:=((flat w).filter (fun (i,j) => i<x || (i==x && y && j==i+1))).map
    (fun (i,j) => (n+i,n+j))
  if !deep then return top
  let p:=tgt w x y
  let verts:=((p.1::p.2::(top.bind (fun (i,j) => [i,j])))).eraseDups
  return flat w ++ verts.map (fun i => (i-n,i)) ++ top

def hist (w x : Nat) (y deep : Bool) : List Nat × List Nat := Id.run do
  let edges:=graph w x y deep
  let bit := fun (p : Bond) => 2^p.1+2^p.2
  let mut s : Array (Nat × Nat) := #[(0,0)]
  for e in edges do
    let old:=s
    for (m,k) in old do s:=s.push (m ^^^ bit e,k+1)
  let mut d:=Array.mkArray 16 0
  let mut n:=Array.mkArray 16 0
  for (m,k) in s do
    if m==0 then d:=d.set! k (d[k]!+1)
    if m==bit (tgt w x y) then n:=n.set! k (n[k]!+1)
  return (n.toList,d.toList)

def padded (l : List Nat) := l ++ List.replicate (16-l.length) 0
theorem before :
    [false,true].all (fun y => [0,1].all (fun x =>
      hist 3 x y false == (padded [],padded [1]))) := by native_decide

theorem x0 : hist 3 0 false true =
   (padded [0,0,0,1,0,1,0,2],padded [1,0,0,0,2,0,1]) := by native_decide
theorem x1 : hist 3 1 false true =
   (padded [0,0,0,1,0,2,0,9,0,4],padded [1,0,0,0,4,0,5,0,5,0,1]) := by native_decide
theorem y0 : hist 3 0 true true =
   (padded [0,0,0,1,0,3,0,3,0,1],padded [1,0,0,0,3,0,2,0,2]) := by native_decide
theorem y1 : hist 3 1 true true =
   (padded [0,0,0,1,0,7,0,5,0,13,0,6],padded [1,0,0,0,5,0,7,0,14,0,5]) := by native_decide

theorem xStrict (t : ℝ) (ht : 0<t) (h : t<1) :
    (t^3+t^5+2*t^7)/(1+2*t^4+t^6) <
    (t^3+2*t^5+9*t^7+4*t^9)/(1+4*t^4+5*t^6+5*t^8+t^10) := by
  apply (div_lt_div_iff (by positivity) (by positivity)).2
  have h' : 0<1-t^2 := by nlinarith [mul_pos (by linarith : 0<1-t) (by linarith : 0<1+t)]
  have hpos : 0<t^5*(1-t^2)*(1+t^2)*(2*t^8+7*t^6+t^4+5*t^2+1) := by positivity
  linarith only [hpos]

theorem yStrict (t : ℝ) (ht : 0<t) (h : t<1) :
    (t^3+3*t^5+3*t^7+t^9)/(1+3*t^4+2*t^6+2*t^8) <
    (t^3+7*t^5+5*t^7+13*t^9+6*t^11)/(1+5*t^4+7*t^6+14*t^8+5*t^10) := by
  apply (div_lt_div_iff (by positivity) (by positivity)).2
  have h' : 0<1-t^2 := by nlinarith [mul_pos (by linarith : 0<1-t) (by linarith : 0<1+t)]
  have hpos : 0<t^5*(1-t^2)^2*(t^2+2)*(7*t^8+9*t^6+11*t^4+3*t^2+2) := by positivity
  linarith only [hpos]
end CausalClosure18


