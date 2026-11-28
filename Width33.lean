import Pair32
import Mathlib.Algebra.Module.LinearMap.Basic
namespace Width33
open Pair32
def fromThree (x y : Nat) : Nat :=
  hor 3 (x%64)+dif 3 (x%64) (y%64)+hor 1 (x/64)+dif 1 (x/64) (y/64)+dif 1 ((x/16)%4) (x/64)
theorem physical_suture : ∀ x y : Fin 256,
  fromThree x y = hor 4 x + dif 4 x y := by native_decide
theorem distinguish_ports : canon 3 1=canon 3 16 ∧ dif 1 (1/16) 0=0 ∧
    dif 1 (16/16) 0=1 ∧ fromThree 1 1=2 ∧ fromThree 16 16=3 ∧
    canon 4 1=1 ∧ canon 4 16=4 := by native_decide
def bar (x : Nat) := canon 4 (x ^^^ 153)
def reps := (idx 256).filter (fun x => canon 4 x == x)
def kept := reps.filter (fun x => x<bar x)
def sgn (p x : Nat) := if dif 4 x 0 %2=0 then 1 else p-1
theorem lanes : kept.length=20 ∧ reps.length=44 ∧
  reps.all (fun x => bar (bar x)==x && (if bar x=x then sgn 43 x==1 else true)) := by native_decide
-- D^(-1/2) J D^(1/2) sends the value at bar(x) to a(x) times that value.
-- At q=1/2, a_i=sign_i*2^(h_i-5); also 1/a_i=a_bar(i).
def coeff (p i : Nat) := (sgn p i * 2^(p-1+hor 4 i-5))%p
def direct (p : Nat) : Mat := Id.run do
  let keys := tab 256 (canon 4)
  let cols := kept.map fun j => ((idx 256).filter (fun x => keys[x]! == j),
                                (idx 256).filter (fun x => keys[x]! == bar j))
  let m := fun i (xs : List Nat) => (xs.foldl (fun a x => a+2^(18-fromThree x i)) 0)%p
  return (kept.map fun i =>
    ((kept.zip cols).map fun row =>
      let j := row.1
      let u := row.2.1
      let v := row.2.2
      let ai := coeff p i
      let bj := coeff p (bar j)
      (m i u + neg p (bj*m i v) + neg p (ai*m (bar i) u) + ai*bj*m (bar i) v)%p).toArray).toArray
-- Factor records omit the monic leading coefficient.
def g19 : Vec := #[15,23,29,28,20,26,35,30,8,4,33,5,10,3,23,10,14,8,26]
def g2 : Vec := #[23,39]
def g15 : Vec := #[3,10,3,15,11,8,3,12,40,17,35,24,6,25,2]
def multiply (p : Nat) (a b : Vec) :=
  tab (a.size+b.size-1) (fun i => ((idx (i+1)).foldl (fun s j =>
     s+(a[j]?.getD 0)*(b[i-j]?.getD 0)) 0)%p)
def product (p : Nat) (fs : List Vec) :=
  ((fs.foldl (fun a f => multiply p a (f.push 1)) #[1]).toList.reverse).toArray
theorem real_matrix_37 : charpoly (direct 37) 37 = product 37 [#[25],g19] := by native_decide
theorem real_matrix_41 : charpoly (direct 41) 41 = product 41 [#[3],#[27],#[31],g2,g15] := by native_decide
theorem real_matrix_43 : charpoly (direct 43) 43 = product 43 [Pair32.large] := by native_decide
theorem prime19 : frob 37 g19 19=var 19 ∧
    coprimeCert 37 g19 1 #[0,9,12,20,18,5,13,18,20,26,25,36,5,10,29,26,9,36,11]=true := by native_decide
theorem prime2 : frob 41 g2 2=var 2 ∧ coprimeCert 41 g2 1 #[27,14]=true := by native_decide
theorem prime15 : frob 41 g15 15=var 15 ∧
  coprimeCert 41 g15 5 #[12,36,6,4,3,11,30,2,17,0,12,38,24,31,26]=true ∧
  coprimeCert 41 g15 3 #[15,32,2,32,3,19,34,10,16,4,32,20,9,35,31]=true := by native_decide
-- On the negative checkerboard eigenspace, the whole pair-sum operator
-- becomes the signed difference of two output rows.
theorem minus_compression {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M J : V →ₗ[ℝ] V) (v : V) (hj : J v = -v) :
    M v + J (M (J v)) = M v - J (M v) := by simp [hj, sub_eq_add_neg]
def fixed (w g : Nat) := ((idx (4^w)).filter (fun x =>
    twist w x (g.testBit 0) (g.testBit 1) (g.testBit 2) == x)).length
def eightDims (w t : Nat) : Int := ((idx 8).map (fun g =>
    if dif 2 (g &&& t) 0 % 2=0 then (fixed w g : Int) else -(fixed w g : Int))).sum
theorem small_dims : (idx 8).map (eightDims 3) = ([14,6,6,6,10,10,6,6] : List Int).map (8*·) ∧
    (idx 8).map (eightDims 2) = ([5,1,1,1,2,2,2,2] : List Int).map (8*·) ∧
    (idx 8).map (eightDims 1) = ([2,0,0,0,1,1,0,0] : List Int).map (8*·) := by native_decide
end Width33



