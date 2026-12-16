import Detour189
import Mathlib.Tactic.Positivity

/-! Lifting a pair of monotone orthant walks by one coordinate
and counting ordinary returns in the full lattice. -/
namespace Axes190
open Finset
open scoped BigOperators

def central (n : ℕ) := (2*n).choose n
theorem middle (n : ℕ) : central n*(n.factorial)^2=(2*n).factorial := by
  rw [central,pow_two,←mul_assoc,two_mul,Nat.add_choose_mul_factorial_mul_factorial]

theorem lift_term (n j : ℕ) (h : j≤n) :
    central n*(n.choose j)^2 =
    (2*n).choose (2*j)*central j*central (n-j) := by
  let u := j.factorial
  let v := (n-j).factorial
  have a : n.choose j*u*v=n.factorial := Nat.choose_mul_factorial_mul_factorial h
  apply Nat.eq_of_mul_eq_mul_right (show 0<u^2*v^2 by positivity)
  calc
    _ = central n*(n.choose j*u*v)^2 := by ring
    _ = (2*n).factorial := by rw [a,middle]
    _ = (2*n).choose (2*j)*(2*j).factorial*(2*(n-j)).factorial := by
      rw [Nat.mul_sub_left_distrib,Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = _ := by
      rw [←middle j,←middle (n-j)]
      dsimp only [u,v]
      ring

def orth (d r : ℕ) : ℕ :=
  match d with
  | 0 => if r=0 then 1 else 0
  | k+1 => ∑ j ∈ range (r+1), r.choose j ^ 2 * orth k (r-j)

def walks (d r : ℕ) : ℕ :=
  match d with
  | 0 => if r=0 then 1 else 0
  | k+1 => ∑ j ∈ range (r+1), (2*r).choose (2*j)*central j*walks k (r-j)

theorem lift (d r : ℕ) : walks d r=central r*orth d r := by
  induction d generalizing r with
  | zero => by_cases h : r=0 <;> simp [h,walks,orth,central]
  | succ d ih =>
    rw [walks,orth,mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    rw [ih,←mul_assoc (central r),lift_term r j (Nat.le_of_lt_succ (mem_range.mp hj))]
    ring

theorem one (n : ℕ) : orth 1 n=1 := by
  rw [orth,sum_range_succ]
  have g : (∑ j ∈ range n, n.choose j^2 * orth 0 (n-j))=0 := by
    refine sum_eq_zero (fun j hj => ?_)
    have u := mem_range.mp hj
    simp [orth,show n-j≠0 by omega]
  rw [g]
  simp [orth]

theorem two (n : ℕ) : orth 2 n=central n := by
  rw [orth]
  simp only [one,mul_one,pow_two]
  have c := Detour189.convolve n n n
  unfold central
  rw [two_mul,←c]
  exact sum_congr rfl (fun j hj => by rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hj))])

theorem cubic (n : ℕ) :
    walks 3 n=central n*∑ j ∈ range (n+1), n.choose j^2*central (n-j) := by
  rw [lift,orth]
  simp only [two]

#print axioms middle
#print axioms lift_term
#print axioms lift
#print axioms one
#print axioms two
#print axioms cubic
end Axes190
