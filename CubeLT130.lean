import Obstruction40
namespace CubeLT130
set_option maxRecDepth 5000
open Obstruction40

def shift (v e : Nat) := v <<< (37*e)
def cut (s i j : Nat) := if s.testBit i == s.testBit j then 0 else 1
def bit (s i : Nat) := (s >>> i) % 2
def countbits (s : Nat) := ((List.range 9).map (bit s)).sum
def planar (w : Bool) (s : Nat) := ((List.range 9).map (fun i =>
  (if i%3<2 then cut s i (i+1) else 0) + (if i<6 then cut s i (i+3) else 0) +
  (if w then (if i%3==0 || i%3==2 then bit s i else 0)+(if i<3 || i≥6 then bit s i else 0) else 0))).sum
def gate (only : Bool) (a : Array Nat) (i : Nat) :=
  (Array.range 512).map fun s => (if only && i==4 then 0 else a[s]!) + shift a[s ^^^ (1<<<i)]! 1
def pass (only : Bool) (a : Array Nat) := (List.range 9).foldl (gate only) a
def packed (w only : Bool) : Nat :=
  let cap := (Array.range 512).map (fun s => shift 1 (planar w s + if w then countbits s else 0))
  let after := pass false cap
  let half : Array Nat := (Array.range 512).map fun s => shift (after.get! s) (planar w s)
  let right : Array Nat := pass only half
  ((List.range 512).map fun s => (half.get! s) * (right.get! s)).sum
def digits (a : Nat) (n : Nat) := (List.range n).map fun k => (a >>> (37*k)) % (1<<<37)
def small (w only : Bool) := digits (packed w only) 14
theorem small_wired : small true false = [1,0,0,0,0,0,36,0,0,0,75,0,555,0] ∧
    small true true = [0,0,0,0,0,0,2,0,0,0,10,0,58,0] := by native_decide

theorem small_free : small false false = [2,0,0,16,32,68,84,336,920,1474,3348,7516,16492,34224] ∧
    small false true = [0,0,0,0,0,0,4,0,0,54,64,196,680,1676] := by native_decide
def zLarge (wired : Bool) : P := if wired then [1,0,0,0,0,0,150,0,0,0,365,0,10810,0]
    else [2,0,0,16,80,180,184,848,3256,8500,17568,39588,115414,303732]
def dLarge (wired : Bool) : P := if wired then [0,0,0,0,0,0,2,0,0,0,10,0,286,0]
    else [0,0,0,0,0,0,4,0,0,32,180,360,340,1876]
def seriesLarge (wired : Bool) : P := [1,0,0,0,0,0,-4,0,0,0,-20,0,28,if wired then 0 else -20]
theorem coefficient_division (w : Bool) :
    (times (zLarge w) (seriesLarge w)).take 14 =
    plus (zLarge w) ((dLarge w).map (fun x => -2*x)) := by cases w <;> native_decide
end CubeLT130


