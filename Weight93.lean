import Count59

namespace Weight93

-- In the 4^3 base torus every monomial gets the bitset of its six
-- neighbors. Multiplication by f annihilates (f), since f^2=0 here.
def baseSyndrome (i : Nat) : Nat :=
  let x := i/16
  let y := (i/4)%4
  let z := i%4
  let key := fun x y z : Nat => 16*(x%4)+4*(y%4)+z%4
  ([key (x+1) y z,key (x+3) y z,key x (y+1) z,key x (y+3) z,
    key x y (z+1),key x y (z+3)] : List Nat).foldl
      (fun s v => s ^^^ (1 <<< v)) 0

def pairKeys := (List.range 64).bind fun i =>
  (List.range i).map (fun j => baseSyndrome i ^^^ baseSyndrome j)

theorem base_sidon : pairKeys.eraseDups.length=2016 ∧
    pairKeys.length=2016 ∧ pairKeys.contains 0=false := by native_decide

-- P and Q are the two independent half-period group labels. Targets 0,1,2,3
-- encode 1,P,Q,PQ. An element supported on them is stored as four bits.
def left (a : Nat) := (a%2) + 2*((a/4)%2)
def right (a : Nat) := ((a/2)%2) + 4*((a/4)%2)
def shift (h w : Nat) :=
  (List.range 4).foldl (fun s k =>
    if w.testBit k then s ^^^ (1 <<< (k ^^^ h)) else s) 0
def firstOK (a b h : Nat) : Bool :=
  !(shift h (left a)==left b && shift h (right a)==right b) ||
    (h==0 && a==b)
theorem first_symbol : (List.range 7).all (fun i => (List.range 7).all (fun j =>
    (List.range 4).all (fun h => firstOK (i+1) (j+1) h))) = true := by native_decide

-- The second layer in UV has coefficients at 1,P,Q equal to the three
-- binary minors of the two independent top-bit displacement vectors.
def minor (a b i j : Nat) :=
  ((a.testBit i && b.testBit j) != (a.testBit j && b.testBit i))
theorem second_symbol : (List.range 7).all (fun i => (List.range 7).all (fun j =>
    let a:=i+1; let b:=j+1
    i==j || minor a b 0 1 || minor a b 2 1 || minor a b 0 2)) = true := by native_decide

-- Direct product of A_a B_b + A_b B_a in the four-element group.
def multiply (u v : Nat) := (List.range 4).foldl (fun s i =>
  if u.testBit i then s ^^^ shift i v else s) 0
theorem product_check : (List.range 7).all (fun i => (List.range 7).all (fun j =>
    let a:=i+1; let b:=j+1
    (multiply (left a) (right b) ^^^ multiply (left b) (right a)) ==
      ((if minor a b 0 1 then 1 else 0) +
       (if minor a b 2 1 then 2 else 0) +
       (if minor a b 0 2 then 4 else 0)))) = true := by native_decide
end Weight93
