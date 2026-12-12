import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BinaryBand148
open Finset
open scoped BigOperators
noncomputable section

-- At heights a, a+d, a+d+e on a column with its spin fixed at height 0.
theorem conditional_third (v : ℝ) (a d e : ℕ) :
    v^(a+e) - v^a*v^e - v^(a+d)*v^(d+e) - v^(a+d+e)*v^d
       + 2*v^a*v^(a+d)*v^(a+d+e) =
    -2*v^(a+2*d+e)*(1-(v^2)^a) := by
  simp only [pow_add, pow_mul]
  ring

-- Independent height summation starting at r.
theorem child_sum (u : ℝ) (hu : 0<u) (lt : u<1) (i r : ℕ) :
    HasSum (fun a : ℕ => u^(a+r)*(u^i)^(a+r))
      ((u^(i+1))^r/(1-u^(i+1))) := by
  have pos : 0<u^(i+1) := pow_pos hu _
  have less : u^(i+1)<1 := pow_lt_one hu.le lt (Nat.succ_ne_zero i)
  have h := (hasSum_geometric_of_lt_one pos.le less).mul_left ((u^(i+1))^r)
  rw [div_eq_mul_inv]
  convert h using 1
  funext a
  rw [← mul_pow, ← pow_succ',← pow_add, Nat.add_comm a r]

def factor (u : ℝ) (i k : ℕ) :=
  2*(1-u)*u^(i+k+1)/((1-u^(i+1))*(1-u^(k+1))*(1-u^(i+k+1)))

theorem node_sum (u : ℝ) (hu : 0<u) (lt : u<1) (i k h : ℕ) :
    -2*(1-u) * (∑ r ∈ range h,
       ((u^(i+1))^(r+1)/(1-u^(i+1))) *
       ((u^(k+1))^(r+1)/(1-u^(k+1))) / u^(r+1)) =
    factor u i k * ((u^(i+k+1))^h - 1) := by
  have pos (j : ℕ) : 0 < 1-u^(j+1) :=
    sub_pos.mpr (pow_lt_one hu.le lt (Nat.succ_ne_zero j))
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,mul_add,ih]
    have rearr :
        ((u^(i+1))^(h+1)/(1-u^(i+1))) *
        ((u^(k+1))^(h+1)/(1-u^(k+1))) / u^(h+1) =
        (u^(i+k+1))^(h+1)/((1-u^(i+1))*(1-u^(k+1))) := by
      rw [div_mul_div_comm, ← mul_pow, ← pow_add,show i+1+(k+1)=i+k+1+1 by omega,
        pow_succ u (i+k+1),mul_pow]
      rw [div_div, mul_div_mul_right _ _ (pow_ne_zero (h+1) hu.ne')]
    rw [rearr,pow_succ (u^(i+k+1)) h]
    unfold factor
    have ai := (pos i).ne'
    have ak := (pos k).ne'
    have aj := (pos (i+k)).ne'
    field_simp
    ring

inductive Tree
  | leaf
  | fork (l r : Tree)

def nodes : Tree → ℕ
  | .leaf => 0
  | .fork a b => nodes a + nodes b + 1

def top (u : ℝ) : Tree → ℝ
  | .leaf => 1
  | .fork a b => factor u (nodes a) (nodes b)*top u a*top u b

theorem top_pos (u : ℝ) (hu : 0<u) (lt : u<1) (T : Tree) :
    0 < top u T := by
  have pos (j : ℕ) : 0 < 1-u^(j+1) :=
    sub_pos.mpr (pow_lt_one hu.le lt (Nat.succ_ne_zero j))
  induction T with
  | leaf => exact one_pos
  | fork a b ha hb =>
    rw [top]
    apply mul_pos _ hb
    apply mul_pos _ ha
    exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr lt)) (pow_pos hu _))
      (mul_pos (mul_pos (pos _) (pos _)) (pos _))

def comb : ℕ → Tree
  | 0 => .leaf
  | j+1 => .fork (comb j) .leaf

theorem comb_size (n : ℕ) : nodes (comb n) = n := by
  induction n with
  | zero => rfl
  | succ j ih => simp [comb,nodes,ih]

theorem comb_weight (u : ℝ) (lt : u<1) (n : ℕ) :
    top u (comb n) = ∏ j ∈ range n, 2*u^(j+1)/(1-u^(j+1))^2 := by
  induction n with
  | zero => simp [comb,top]
  | succ n ih =>
    simp only [comb,top,nodes,comb_size,ih,prod_range_succ,factor,Nat.add_zero,
       Nat.zero_add,pow_one,mul_one]
    have h := (sub_pos.mpr lt).ne'
    rw [show (1-u^(n+1))*(1-u)*(1-u^(n+1)) =
        (1-u)*(1-u^(n+1))^2 by ring,
        show 2*(1-u)*u^(n+1) = (1-u)*(2*u^(n+1)) by ring,
        mul_div_mul_left _ _ h, mul_comm]

#print axioms conditional_third
#print axioms child_sum
#print axioms node_sum
#print axioms top_pos
#print axioms comb_weight
end
end BinaryBand148
