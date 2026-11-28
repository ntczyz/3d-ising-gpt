import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace PartitionDesign16
abbrev P := ℤ × ℤ × ℤ
def plus (p q : P) : P := (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)
def neg (p : P) : P := (-p.1,-p.2.1,-p.2.2)
def axis (i : ℕ) : P := if i=0 then (1,0,0) else if i=1 then (0,1,0) else (0,0,1)
def A : List ℕ := [0,1,2,0,1,2,0,1,2,0,1,2]
def B : List ℕ := [0,1,2,0,1,2,1,0,2,0,1,2]
def hidden (w : List ℕ) (n : ℤ) (off : P) : List P :=
  let k := n / (w.length : ℤ)
  let r := (n % (w.length : ℤ)).toNat
  let c (j : ℕ) : ℤ := k * (w.count j : ℤ) + ((w.take r).count j : ℤ)
  let p := plus off (c 0,c 1,c 2)
  if n%2=0 then [p,plus (plus p (neg (axis (w[((n-1)%(w.length : ℤ)).toNat]!)))) (axis w[r]!)]
  else [p]
def dirs : List P := [axis 0,axis 1,axis 2]
def halo (w : List ℕ) (n : ℤ) (off : P) : List P :=
  hidden w n off ++ ((hidden w (n-1) off).bind fun p => dirs.map (plus p)) ++
  ((hidden w (n+1) off).bind fun p => dirs.map fun e => plus p (neg e))
def safe (w : List ℕ) (d : P) (i : ℕ) : Bool :=
  let n : ℤ := i
  let l := halo w n (neg d)
  let r := halo w n d
  let l' := halo w (n+1) (neg d)
  let r' := halo w (n+1) d
  !(l.any r.contains) &&
   !(l.any fun p => dirs.any fun e => r'.contains (plus p e)) &&
   !(r.any fun p => dirs.any fun e => l'.contains (plus p e))
theorem true_separation :
    ([A,B,A++B,B++A].all fun w =>
      ([(2,-1,-1),(1,1,-2)] : List P).all fun d =>
        (List.range w.length).all (safe w d)) = true := by native_decide
open scoped BigOperators in
theorem wing_pair {I J : Type*} [Fintype I] [Fintype J]
    (L : I → ℝ) (R : J → ℝ) (M : I → J → ℝ) :
    (∑ i, ∑ j,(L i * R j) * M i j) = ∑ i,L i * ∑ j,M i j * R j := by
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
end PartitionDesign16
