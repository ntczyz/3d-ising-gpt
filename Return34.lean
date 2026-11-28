import Hidden31
import Mathlib.Algebra.BigOperators.Ring
namespace Return34
open Hidden31 (sourceSize)
def turn (p : Nat × Nat) := (p.2, 2-p.1)
def spinIndex (k x : Nat) :=
  let p := (x/3,x%3)
  let p' := if 4≤k then (p.2,p.1) else p
  let y := (turn^[k%4]) p'
  3*y.1+y.2
def transformMask (k x : Nat) := ((List.range 9).map fun i =>
  if x.testBit i then 2^(spinIndex k i) else 0).sum
def orbit (x : Nat) := ((List.range 8).map (fun k => transformMask k x)).eraseDups
def orbitTable := Array.ofFn fun i : Fin 512 => orbit i.val
def least (m : Nat) := (orbitTable[m]!).foldl min m
def reps := ((List.range 512).filter (fun m => sourceSize m % 2 == 0 && least m == m))
def inQ (m : Nat) := (m &&& 186) != m
theorem kinds : reps.length=51 ∧ (reps.filter inQ).length=45 ∧
    ((reps.filter inQ).filter fun m => sourceSize m == 2)=[3,5,12,17,68] := by native_decide
def base := Hidden31.horizontal Hidden31.emptyWeight
def entry (s r k : Nat) : Int :=
  if k<sourceSize s || 12<k-sourceSize s then 0 else
    ((orbitTable[r]!).map fun u => Hidden31.atDegree base (k-sourceSize s) (s ^^^ u)).sum
def row (s r : Nat) := (List.range 22).map (entry s r)
-- The inter-orbit polynomial collects every actual horizontal subset and vertical source.
theorem one_class :
    row 3 0=[0,0,0,1,0,1,0,5,0,7,0,2,0,0,0,0,0,0,0,0,0,0] ∧
    row 3 3=[0,0,1,0,8,0,22,0,60,0,33,0,4,0,0,0,0,0,0,0,0,0] ∧
    row 34 3=[0,0,0,2,0,18,0,44,0,44,0,18,0,2,0,0,0,0,0,0,0,0] := by native_decide
def paths (b m : ℝ) : Nat → ℝ | 0 => b | n+1 => m*paths b m n
theorem repeated (a b m : ℝ) (n : Nat) : a*paths b m n = a*b*m^n := by
  suffices h : paths b m n=b*m^n by rw [h]; ring
  induction n with
  | zero => simp [paths]
  | succ n ih => simp [paths,ih,pow_succ]; ring

def support (i : Nat) : List (Nat × Int) :=
  match i with
  | 0 => [(15,1),(45,-1),(99,1),(105,-1)]
  | 1 => [(27,1),(57,-2),(114,1)]
  | _ => [(95,1),(125,-2),(245,1)]
def wt (i r : Nat) := ((support i).map fun a => if a.1=r then a.2 else 0).sum
def degree (i : Nat) := if i=2 then 6 else 4
def binom6 : List Int := [1,0,-6,0,15,0,-20,0,15,0,-6,0,1]
def lambda (i k : Nat) : Int :=
  if k<degree i then 0 else (binom6.get? (k-degree i)).getD 0
def left (i r k : Nat) := ((support i).map fun a => a.2*entry a.1 r k).sum
set_option maxRecDepth 8000 in
theorem three_left :
    ∀ (i : Fin 3), ∀ r ∈ reps, ∀ (k : Fin 22), left i.val r k.val=wt i.val r*lambda i.val k.val := by
  native_decide
def testFun (i x : Nat) := ((support i).map fun a =>
  a.2*((8/(orbitTable[a.1]!).length:Nat):Int)*
    (((orbitTable[a.1]!).map fun s => if sourceSize (s &&& x)%2=0 then (1:Int) else -1).sum)).sum
def bad (x : Nat) := (Hidden31.edges.filter fun e => sourceSize (e &&& x)==1).length
theorem flat_support : ∀ (i : Fin 3) (x : Fin 512), testFun i.val x.val=0 ∨ bad x.val=6 := by
  native_decide
theorem pure : ∀ (i : Fin 3), ∀ a ∈ support i.val,
    sourceSize a.1=degree i ∧ inQ a.1=true := by native_decide
theorem energy_test {Ω : Type*} (S : Finset Ω) (f v h : Ω → ℝ) (L : ℝ)
    (hf : ∀ x ∈ S, f x=0 ∨ h x=L) :
    (∑ x ∈ S, f x*(h x*v x)) = L*(∑ x ∈ S, f x*v x) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rcases hf x hx with z|z
  · simp [z]
  · rw [z]; ring
end Return34

