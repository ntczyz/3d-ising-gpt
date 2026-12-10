import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean

namespace StringPort146
open scoped BigOperators

/-- In the real Jordan–Wigner gauge, P is the parity string to the left,
    and Z, X are the operators on the next spin. -/
theorem jordan_pair {M : Type*} [Monoid M] (P Z X : M)
    (hc : Z*P=P*Z) (hp : P*P=1) (hz : Z*Z=1) :
    (P*Z)*(P*(Z*X))=X := by
  calc
    _ = P*((Z*P)*(Z*X)) := by simp [mul_assoc]
    _ = (P*P)*((Z*Z)*X) := by rw [hc]; simp [mul_assoc]
    _ = X := by rw [hp,hz]; simp

def parityPrefix {M : Type*} [Monoid M] (f : ℕ → M) : ℕ → M
  | 0 => 1
  | n+1 => parityPrefix f n*f n

/-- Every interior spin, for any width, is an odd product of Majoranas. -/
theorem jordan_string {M : Type*} [Monoid M] (A B X Z : ℕ → M)
    (pair : ∀ j, A j*B j=X j)
    (last : ∀ j, A j=parityPrefix X j*Z j)
    (sq : ∀ j, parityPrefix X j*parityPrefix X j=1) (j : ℕ) :
    parityPrefix (fun i => A i*B i) j*A j=Z j := by
  have he : (fun i => A i*B i)=X := funext pair
  rw [he,last,← mul_assoc,sq,one_mul]

abbrev Row := Array Int
def makeRow (f : Nat → Int) : Row := ((List.range 8).map f).toArray
def spin (s j : Nat) : Int := if s/2^j%2=0 then 1 else -1
def hweight (p q : Int) (s : Nat) : Int :=
  (q+p*spin s 0*spin s 1)*(q+p*spin s 1*spin s 2)
def vweight (p q : Int) (s u : Nat) : Int :=
  (q+p*spin s 0*spin u 0)*(q+p*spin s 1*spin u 1)*(q+p*spin s 2*spin u 2)
def advance (p q : Int) (row : Row) : Row :=
  makeRow fun u => hweight p q u*((List.range 8).map (fun s => row[s]!*vweight p q s u)).sum
def action (k : Nat) (row : Row) : Row := makeRow fun s =>
  let f := Nat.xor s 1
  match k with
  | 0 => spin s 0*row[s]!  -- A₁
  | 1 => spin f 0*row[f]!  -- B₁
  | 2 => spin s 1*row[f]!  -- A₂
  | _ => spin s 1*row[s]!  -- central physical Z₂

/-- Actual 3×4 spin matrix with 8 horizontal and 9 longitudinal bonds.
    Each bond has weight q+p σσ'. Marks at equal heights keep list order. -/
def moment (p q : Int) (marks : List (Nat × Nat)) : Int := Id.run do
  let mut row := makeRow (hweight p q)
  for h in [:4] do
    for mark in marks do
      if mark.1=h then row := action mark.2 row
    if h<3 then row := advance p q row
  return row.toList.sum

def pf (a : Array Int) : Nat → List Nat → Int
  | 0,_ => 1
  | _+1,[] => 0
  | n+1,i::ls => (ls.enum.map fun jk =>
    (if jk.1%2=0 then 1 else -1)*a[i*12+jk.2]!*pf a n (ls.erase jk.2)).sum

def tests (p q : Int) : Bool := Id.run do
  let z := moment p q []
  let four := moment p q [(0,3),(1,3),(2,3),(3,3)]
  let pair := fun i j => moment p q [(i,3),(j,3)]
  let a := ((List.range 144).map fun n =>
    let i := n/12
    let j := n%12
    if i<j then moment p q [(i/3,i%3),(j/3,j%3)] else 0).toArray
  let pf12 := pf a 6 (List.range 12)
  let defect := z*four-pair 0 1*pair 2 3+pair 0 2*pair 1 3-pair 0 3*pair 1 2
  return pf12==four*z^5 &&
    defect==(2:Int)^26*p^8*q^8*(q^2-p^2)^5*(q^4-p^4)^2

/-- All raw moments have degree ≤17 in p, hence the first tested polynomial
    has degree ≤102. 103 distinct integer evaluations certify its vanishing. -/
theorem interpolation_nodes : (List.range 103).all (fun p => tests p 1)=true := by native_decide
theorem uniform_instance : tests 109 500=true := by native_decide

theorem enough_nodes (f : Polynomial Int) (bound : f.natDegree≤102)
    (zeros : ∀ n : Fin 103, f.eval (n.val:Int)=0) : f=0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
    (f:=fun n : Fin 103 => (n.val:Int)) _ zeros
  · simpa using Nat.lt_succ_of_le bound
  · intro i j h
    apply Fin.ext
    exact Int.ofNat.inj h

/-- The two outer odd propagations give u,v, and y is the middle propagation
    with the vacuum removed. This step preserves a width-independent constant 1. -/
theorem cut_bound {I : Type*} [Fintype I]
    (u v y : I → ℝ) (s : ℝ) (hs : 0≤s) (a b c : ℕ)
    (hu : ∑ i,(u i)^2≤(s^a)^2) (hv : ∑ i,(v i)^2≤(s^c)^2)
    (hy : ∑ i,(y i)^2≤(s^(2*b))^2*(∑ i,(v i)^2)) :
    |∑ i,u i*y i| ≤ s^(a+2*b+c) := by
  have hb : (∑ i,u i*y i)^2 ≤ (s^(a+2*b+c))^2 := by
    calc
      _ ≤ (∑ i,(u i)^2)*(∑ i,(y i)^2) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u y
      _ ≤ (s^a)^2*((s^(2*b))^2*(s^c)^2) := mul_le_mul hu
        (hy.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))
        (Finset.sum_nonneg fun i _ => sq_nonneg (y i)) (sq_nonneg _)
      _ = _ := by simp only [pow_add,mul_pow,mul_assoc]
  have hr := pow_nonneg hs (a+2*b+c)
  rw [← sq_abs] at hb
  nlinarith [abs_nonneg (∑ i,u i*y i)]

theorem plane_rate : ((11/50:ℚ)*(1+11/50)/(1-11/50))=671/1950 ∧ (671:ℚ)/1950<1 := by
  norm_num

#print axioms jordan_pair
#print axioms jordan_string
#print axioms interpolation_nodes
#print axioms uniform_instance
#print axioms enough_nodes
#print axioms cut_bound
#print axioms plane_rate
end StringPort146
