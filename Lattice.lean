import Lean

namespace CubicIsing

-- A layer has sites (x,y) encoded by x + a*y. Free boundary in every axis.
def spinBit (s i : Nat) := s / 2^i % 2
def cut (s i t j : Nat) := if spinBit s i == spinBit t j then 0 else 1
def states (a b : Nat) := List.range (2^(a*b))
def sites (a b : Nat) := (List.range b).bind fun y =>
  (List.range a).map fun x => (x,y)

def inside (a b s : Nat) : Nat :=
  ((sites a b).map fun (x,y) =>
    let i := x + a*y
    (if x+1 < a then cut s i s (i+1) else 0) +
    (if y+1 < b then cut s i s (i+a) else 0)).foldr (· + ·) 0

def between (a b s t : Nat) : Nat :=
  ((List.range (a*b)).map fun i => cut s i t i).foldr (· + ·) 0

-- Bond count after appending the next layer to an optional previous layer.
def added (a b : Nat) (prev : Option Nat) (s : Nat) :=
  inside a b s + prev.elim 0 (fun t => between a b t s)

def boxes (a b : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | h+1 => (states a b).bind fun s => (boxes a b h).map (s :: ·)

def broken (a b : Nat) (prev : Option Nat) : List Nat → Nat
  | [] => 0
  | s :: ss => added a b prev s + broken a b (some s) ss

def bondCount (a b h : Nat) :=
  (a-1)*b*h + a*(b-1)*h + a*b*(h-1)

-- H/J on boxes a b h: each broken bond adds two to the aligned energy.
def reducedEnergy (a b h : Nat) (ss : List Nat) : Int :=
  2 * Int.ofNat (broken a b none ss) - Int.ofNat (bondCount a b h)

-- Transfer recursion for an arbitrary terminal function of the total cut count.
-- Use an indicator function for a density-of-states coefficient.
def transfer (a b : Nat) : Nat → Option Nat → Nat → (Nat → Nat) → Nat
  | 0, _, k, f => f k
  | h+1, prev, k, f =>
    ((states a b).map fun s =>
      transfer a b h (some s) (k + added a b prev s) f).foldr (· + ·) 0

def mass {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).foldr (· + ·) 0

private theorem mass_append {α : Type} (xs ys : List α) (f : α → Nat) :
    mass (xs ++ ys) f = mass xs f + mass ys f := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simpa [mass, Nat.add_assoc] using congrArg (f x + ·) ih

private theorem mass_bind {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    mass (xs.bind g) f = mass xs (fun x => mass (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change mass (g x ++ xs.bind g) f = mass (g x) f + _
    rw [mass_append, ih]
    rfl

private theorem mass_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    mass (xs.map g) f = mass xs (fun x => f (g x)) := by
  simp [mass, List.map_map, Function.comp_def]

theorem transfer_exact (a b h : Nat) (prev : Option Nat) (k : Nat) (f : Nat → Nat) :
    transfer a b h prev k f = mass (boxes a b h) (fun ss => f (k + broken a b prev ss)) := by
  induction h generalizing prev k with
  | zero => simp [transfer, boxes, mass, broken]
  | succ h ih =>
    simp only [boxes, mass_bind, mass_map, broken, ← Nat.add_assoc]
    change mass (states a b) _ = _
    simp only [ih]

def density (a b h m : Nat) :=
  transfer a b h none 0 (fun k => if k == m then 1 else 0)

theorem density_exact (a b h m : Nat) :
    density a b h m = mass (boxes a b h) (fun ss =>
      if broken a b none ss == m then 1 else 0) := by
  simp [density, transfer_exact]

#print axioms transfer_exact
#print axioms density_exact
-- At exp(2K)=2 each aligned bond has relative weight 2.
-- Fix two opposite spins, and let j of the other four be positive.
def starWeight (j : Nat) := 2^(j+1) + 2^(5-j)

-- Any product of factors on at most two of the four free bits has
-- identical products over the even and odd parity classes (in each
-- class each assignment to any selected pair occurs twice).
theorem star_parity_products_differ :
    starWeight 0 * (starWeight 2)^6 * starWeight 4 ≠
      (starWeight 1)^4 * (starWeight 3)^4 := by decide

#print axioms star_parity_products_differ
end CubicIsing



