import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace SquareCaps139

abbrev Site := Fin 4

inductive Pair where
  | p01 | p02 | p03 | p12 | p13 | p23
  deriving DecidableEq
open Pair

def states := [p01,p02,p03,p12,p13,p23]

def endpoints : Pair → Site × Site
  | p01 => (0,1) | p02 => (0,2) | p03 => (0,3)
  | p12 => (1,2) | p13 => (1,3) | p23 => (2,3)

/-- The six labels represent all unordered two-site configurations exactly once. -/
theorem complete :
    ∀ a b : Site, a < b →
      (states.filter (fun s => endpoints s == (a,b))).length = 1 := by decide

def neighbor (a b : Site) : Bool :=
  (a.val+1)%4 == b.val || (b.val+1)%4 == a.val
def cap (p : Pair) : Bool := neighbor (endpoints p).1 (endpoints p).2

def capTable : Pair → Bool
  | p02 | p13 => false
  | _ => true

theorem cap_table (p : Pair) : cap p = capTable p := by cases p <;> decide

/-- Exactly one site stays fixed while the other moves along an edge of C4. -/
def hop (p q : Pair) : Bool :=
  let (a,b) := endpoints p
  let (c,d) := endpoints q
  (a == c && neighbor b d) || (a == d && neighbor b c) ||
  (b == c && neighbor a d) || (b == d && neighbor a c)

theorem bipartite (p q : Pair) : hop p q = (cap p != cap q) := by
  cases p <;> cases q <;> decide

/-- The full matching sector has two cap matchings, classified by the
partner of site 0. Given that partner the remaining sites must match. -/
theorem full_cap :
    ([(p01,p23),(p02,p13),(p03,p12)].filter
      (fun z => cap z.1 && cap z.2)).length = 2 := by decide

def vector (edge diagonal : ℕ) (p : Pair) : ℕ := if cap p then edge else diagonal

def step (f : Pair → ℕ) (p : Pair) : ℕ :=
  (states.map (fun q => if hop p q then f q else 0)).sum

theorem quotient (e d : ℕ) : step (vector e d) = vector (2*d) (4*e) := by
  funext p
  cases p <;> simp [step,vector,states,bipartite,cap_table,capTable] <;> omega

def walks : ℕ → Pair → ℕ
  | 0 => vector 1 0
  | n+1 => step (walks n)

theorem walk_parity (r : ℕ) :
    walks (2*r) = vector (8^r) 0 ∧
    walks (2*r+1) = vector 0 (4*8^r) := by
  induction r with
  | zero =>
    simp only [Nat.mul_zero, pow_zero]
    exact ⟨rfl, by change step (vector 1 0) = _; rw [quotient]⟩
  | succ r ih =>
    have even : walks (2*(r+1)) = vector (8^(r+1)) 0 := by
      rw [show 2*(r+1) = (2*r+1)+1 by omega, walks, ih.2, quotient, pow_succ]
      rw [Nat.mul_zero, ← Nat.mul_assoc, Nat.mul_comm (8^r) 8]
    refine ⟨even, ?_⟩
    rw [walks, even, quotient, Nat.mul_zero]

def capSum (f : Pair → ℕ) := (states.map (fun p => if cap p then f p else 0)).sum

theorem four_caps (e d : ℕ) : capSum (vector e d) = 4*e := by
  simp [capSum,vector,states,cap_table,capTable]
  omega

theorem capped_walks (r : ℕ) :
    capSum (walks (2*r)) = 4*8^r ∧ capSum (walks (2*r+1)) = 0 := by
  simp [(walk_parity r).1,(walk_parity r).2,four_caps]

section Newton
variable {R : Type*} [CommRing R]

theorem cap_factorization (u v y : R) (inv : u*v = 1) :
    (1+2*u*y)*(1+2*v*y)=1+2*(u+v)*y+4*y^2 := by
  linear_combination 4*y^2*inv

/-- Newton power sums for the two eigen-branches of the cap polynomial. -/
theorem newton_recurrence (a b : R) (k : ℕ) :
    a^(k+2)+b^(k+2) =
    (a+b)*(a^(k+1)+b^(k+1))-a*b*(a^k+b^k) := by ring

open PowerSeries
noncomputable section

def branch (a : R) : PowerSeries R := 1 + C R a * X
def geom (a : R) : PowerSeries R := PowerSeries.mk (fun n => (-a)^n)

theorem branch_geom (a : R) : branch a * geom a = 1 := by
  rw [branch, add_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp [geom, coeff_C_mul, coeff_zero_X_mul]
  | succ n =>
    simp only [map_add, geom, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_one,
      Nat.succ_ne_zero, if_false, pow_succ]
    ring

def logSlope (a b : R) : PowerSeries R := C R a * geom a + C R b * geom b

theorem slope_coeff (a b : R) (k : ℕ) :
    coeff R k (logSlope a b) = (-1)^k * (a^(k+1)+b^(k+1)) := by
  simp only [logSlope, map_add, coeff_C_mul, geom, coeff_mk,
    neg_eq_neg_one_mul a, neg_eq_neg_one_mul b, mul_pow, pow_succ]
  ring

/-- The Newton series really is the logarithmic derivative of the cap product. -/
theorem log_derivative (a b : R) :
    (branch a*branch b)*logSlope a b = derivative R (branch a*branch b) := by
  have deriv (x : R) : derivative R (branch x) = C R x := by
    simp [branch, Derivation.leibniz, smul_eq_mul]
  rw [Derivation.leibniz, deriv, deriv, smul_eq_mul, smul_eq_mul, logSlope]
  calc
    _ = (branch a * geom a) * (C R a * branch b) +
        (branch b * geom b) * (C R b * branch a) := by ring
    _ = _ := by rw [branch_geom,branch_geom]; ring

end

end Newton

section Exponential
open PowerSeries
noncomputable section

def rootSeries (c : ℝ) : PowerSeries ℝ :=
  C ℝ 2 * rescale c (exp ℝ)

theorem root_moment (c : ℝ) (k n : ℕ) :
    (n.factorial : ℝ) * coeff ℝ n ((rootSeries c)^k) =
      2^k * ((k : ℝ)*c)^n := by
  rw [rootSeries, mul_pow, ← map_pow, ← map_pow, exp_pow_eq_rescale_exp,
    rescale_rescale, coeff_C_mul, coeff_rescale, coeff_exp]
  push_cast
  have pos : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  field_simp

theorem paired_even_moment (c : ℝ) (hc : c^2 = 8) (k r : ℕ) :
    ((2*r).factorial : ℝ) *
        coeff ℝ (2*r) ((rootSeries c)^k + (rootSeries (-c))^k) =
      2^(k+1) * (8*(k : ℝ)^2)^r := by
  rw [map_add, mul_add, root_moment, root_moment, mul_neg,
    pow_mul, pow_mul, neg_sq, mul_pow, hc]
  ring

theorem paired_odd_moment (c : ℝ) (k r : ℕ) :
    ((2*r+1).factorial : ℝ) *
        coeff ℝ (2*r+1) ((rootSeries c)^k + (rootSeries (-c))^k) = 0 := by
  rw [map_add, mul_add, root_moment, root_moment, mul_neg,
    pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]
  ring

theorem root_product (c : ℝ) : rootSeries c * rootSeries (-c) = 4 := by
  unfold rootSeries
  rw [mul_mul_mul_comm, exp_mul_exp_eq_exp_add, add_right_neg,
    rescale_zero, RingHom.comp_apply, constantCoeff_exp, map_one, mul_one, ← map_mul]
  norm_num

/-- The coefficient of y^(k+1) in the normalized cap logarithm, differentiated
2r times in the defect variable at zero, including the integration factor. -/
theorem log_cap_even (c : ℝ) (hc : c^2 = 8) (k r : ℕ) :
    ((2*r).factorial : ℝ) *
      coeff ℝ (2*r) (coeff (PowerSeries ℝ) k
        (logSlope (rootSeries c) (rootSeries (-c)))) / (k+1) =
      (-1)^k * 2^(k+2) / (k+1) * (8*((k+1 : ℕ) : ℝ)^2)^r := by
  rw [slope_coeff]
  have sign : ((-1 : PowerSeries ℝ)^k) = C ℝ ((-1 : ℝ)^k) := by simp
  rw [sign, coeff_C_mul]
  have H := paired_even_moment c hc (k+1) r
  calc
    _ = (-1)^k * (((2*r).factorial : ℝ) * coeff ℝ (2*r)
          ((rootSeries c)^(k+1)+(rootSeries (-c))^(k+1))) / (k+1) := by ring
    _ = _ := by rw [H]; ring

end
end Exponential

#print axioms complete
#print axioms bipartite
#print axioms full_cap
#print axioms capped_walks
#print axioms cap_factorization
#print axioms newton_recurrence
#print axioms slope_coeff
#print axioms log_derivative
#print axioms paired_even_moment
#print axioms paired_odd_moment
#print axioms root_product
#print axioms log_cap_even

end SquareCaps139
