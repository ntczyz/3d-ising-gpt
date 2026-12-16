import Fan190
import Flip190
import Mathlib.Tactic.FieldSimp

/-! Each of the four length-three detours has its own two internal spins.
The remaining two leaves have spin sums 2 and do not affect the ratio. -/
namespace FanBox190
open Flip190 Fan190 Finset
open scoped BigOperators
noncomputable section

theorem bool_sum (f : Bool → ℝ) : (∑ i : Bool, f i)=f true + f false := by
  rw [show (Finset.univ : Finset Bool)={true,false} by decide]
  simp

def edge (t : ℝ) (x y : Bool) := 1+t*spin x*spin y
def arm (t : ℝ) (x y : Bool) :=
  ∑ a : Bool, ∑ b : Bool, edge t x a * edge t a b * edge t b y

theorem chain (t : ℝ) (x y : Bool) :
    arm t x y=4*(1+t^3*spin x*spin y) := by
  simp only [arm, bool_sum,edge]
  have a : spin true=1 := rfl
  have b : spin false= -1 := rfl
  rw [a,b]
  ring

theorem leaf (t : ℝ) (x : Bool) :
    (∑ a : Bool, edge t x a)=2 := by
  simp [bool_sum,edge,spin]
  ring

def W (t : ℝ) (x y : Bool) := edge t x y * (arm t x y)^4
def plus (t : ℝ) := (1+t)*(1+t^3)^4
def minus (t : ℝ) := (1-t)*(1-t^3)^4
theorem endpoint (t : ℝ) (x y : Bool) :
    W t x y=4^4*(if x=y then plus t else minus t) := by
  rw [W,chain]
  cases x <;> cases y <;> norm_num [edge,spin,plus,minus] <;> ring

def den (z : ℝ) := 1+4*z^2+6*z^3+4*z^5+z^6
def num (z : ℝ) := (1-z)*(1+z^3)

theorem pair (t : ℝ) :
    ((∑ x : Bool, ∑ y : Bool, W t x y) = 4^5 * den (t^2)) ∧
    ((∑ x : Bool, ∑ y : Bool, (spin x*spin y-t)*W t x y) =
      4^5 * (4*t^3*num (t^2))) := by
  simp only [bool_sum,endpoint]
  norm_num [den,num,plus,minus,spin]
  constructor <;> ring

theorem correction (t : ℝ) :
    (∑ x : Bool, ∑ y : Bool, (spin x*spin y-t)*W t x y) /
      (∑ x : Bool, ∑ y : Bool, W t x y) = 4*t^3*num (t^2)/den (t^2) := by
  rw [(pair t).1,(pair t).2]
  exact mul_div_mul_left _ _ (by norm_num)

def insertAt (v : ℕ → ℤ) (p i : ℕ) := if p≤i then v (i-p) else 0
def lhs (v : ℕ → ℤ) (i : ℕ) :=
  v i + 4*insertAt v 2 i+6*insertAt v 3 i+4*insertAt v 5 i+insertAt v 6 i
def rhs (i : ℕ) : ℤ :=
  (if i=1 then 1 else 0)-(if i=2 then 1 else 0)+
  (if i=4 then 1 else 0)-(if i=5 then 1 else 0)

theorem recurrence (i : ℕ) : lhs u i=rhs i := by
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | n+6 =>
    simp only [lhs,rhs,insertAt,if_pos (show 2≤n+6 by omega),if_pos (show 3≤n+6 by omega),
      if_pos (show 5≤n+6 by omega),if_pos (show 6≤n+6 by omega),
      if_neg (show n+6≠1 by omega),if_neg (show n+6≠2 by omega),
      if_neg (show n+6≠4 by omega),if_neg (show n+6≠5 by omega),
      show n+6-2=n+4 by omega,show n+6-3=n+3 by omega,show n+6-5=n+1 by omega,
      show n+6-6=n by omega]
    simpa using recur n

theorem unique (v : ℕ → ℤ) (h : ∀ i, lhs v i=rhs i) : v=u := by
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have a (p : ℕ) (hp : 0<p) : insertAt v p i=insertAt u p i := by
      by_cases e : p≤i
      · simp only [insertAt,if_pos e,ih (i-p) (by omega)]
      · simp only [insertAt,if_neg e]
    have b := (h i).trans (recurrence i).symm
    unfold lhs at b
    rw [a 2 (by omega),a 3 (by omega),a 5 (by omega),a 6 (by omega)] at b
    omega

theorem all_coefficients (v : ℕ → ℤ) (h : ∀ i, lhs v i=rhs i) (j : ℕ) :
    4*v (j+1)≠0 := by
  rw [unique v h]
  exact mul_ne_zero (by norm_num) (Fan190.never _ (by omega))

#print axioms chain
#print axioms leaf
#print axioms endpoint
#print axioms pair
#print axioms correction
#print axioms recurrence
#print axioms unique
#print axioms all_coefficients
end
end FanBox190
