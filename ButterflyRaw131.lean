import ButterflyDigits131
import BrickLT130
import Mathlib.Data.Nat.Digits

namespace ButterflyTable131
open Butterfly131

def base (a b c : Nat) := 2^(a*(b*c)+1)
def digit (b m k : Nat) := (m/(b^k))%b

def boxEnergy (p a b c : Nat) : Array Int := Id.run do
  let B := base a b c
  let value := partition B (a-1) b c
  let z : Array Int := (Array.range (p+1)).map (fun k => (digit B value k : Int))
  let mut energy := #[]
  for i in [:p+1] do
    let mut v : Int := 2*(i:Int)*z[i]!
    for j in [:i] do v := v-z[j+1]!*energy[i-1-j]!
    energy := energy.push v
  return energy

theorem row_agrees (b c s : Nat) : Butterfly131.rowCost b c s=BrickLT130.rowCost b c s := rfl

def compareAll (p : Nat) := Id.run do
  let h := (p+6)/4
  for i in [:h] do
    let a := i+1
    for j in [:a] do
      let b := j+1
      for k in [:b] do
        let c := k+1
        if a+b+c≤h && h-(a+b+c)<6 then
          if boxEnergy p a b c != BrickLT130.box p a b c then return false
  return true

theorem all_boxes_48 : compareAll 48=true := by native_decide

-- This second check says exactly what the integer array means, without making
-- the conclusion depend on a second implementation of integer series division.
def boxValid (a b c : Nat) :=
  let B := base a b c
  let value := partition B (a-1) b c
  let z := (Array.range 49).map (fun k => (digit B value k : Int))
  let d := BrickLT130.box 48 a b c
  (List.range 49).all fun k =>
    d[k]! == 2*(k:Int)*z[k]! -
      ((List.range k).map fun i => z[k-i]!*d[i]!).sum

-- Offsets reduce the finite universal quantifier to the support simplex.
def guarded (a b c : Nat) : Bool :=
  if c≤b ∧ b≤a ∧ 8≤a+b+c ∧ a+b+c≤13 then boxValid a b c else true

theorem all_guarded : ∀ a b c : Fin 13, guarded (a.val+1) (b.val+1) (c.val+1)=true := by
  native_decide

theorem all_valid : ∀ a b c : Fin 13,
    c.val≤b.val → b.val≤a.val → 8≤(a.val+1)+(b.val+1)+(c.val+1) →
    (a.val+1)+(b.val+1)+(c.val+1)≤13 → boxValid (a.val+1) (b.val+1) (c.val+1)=true := by
  intro a b c cb ba lo hi
  simpa [guarded,cb,ba,lo,hi] using all_guarded a b c

end ButterflyTable131
