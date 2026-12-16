import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Explicit bound for the positive-field tail when |u_k| ≤ 4 k. -/
namespace Tails192
open Finset
open scoped BigOperators
noncomputable section

def tail (z : ℝ) (m : ℕ) := 4*z^(m+1)*(1+m*(1-z))/(1-z)^2

theorem charge (z : ℝ) (h : z<1) (m : ℕ) :
    tail z m=4*((m:ℝ)+1)*z^(m+1)+tail z (m+1) := by
  have e := (sub_pos.mpr h).ne'
  rw [tail,tail,pow_succ z (m+1),Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem partial_bound (z : ℝ) (h : z<1) (p : 0≤z) (m k : ℕ) :
    ∑ i ∈ range k, 4*((m:ℝ)+i+1)*z^(m+i+1) ≤ tail z m := by
  have pos (n : ℕ) : 0≤tail z n := by
    have d := sub_pos.mpr h
    unfold tail
    positivity
  have g (l : ℕ) :
      (∑ i ∈ range l, 4*((m:ℝ)+i+1)*z^(m+i+1))+tail z (m+l)=tail z m := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,add_assoc,←Nat.add_assoc m l 1,←Nat.cast_add,←charge z h,ih]
  linarith only [pos (m+k),g k]

theorem bernoulli (x : ℝ) (h : 0≤x) (m : ℕ) :
    1+m*x ≤ (1+x)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    have z := mul_le_mul_of_nonneg_right ih (show 0≤1+x by positivity)
    have u : 0≤(m:ℝ)*x^2 := by positivity
    linarith only [z,u]

theorem half (m : ℕ) (h : 0<m) :
    ((m:ℝ)/(m+1))^m ≤ 1/2 := by
  have r : 0<(m:ℝ) := by exact_mod_cast h
  have g := bernoulli (1/m) (by positivity) m
  rw [show (1:ℝ)+1/m=(m+1)/m by field_simp,
    mul_one_div,div_self r.ne',one_add_one_eq_two] at g
  rw [show (m:ℝ)/(m+1)=1/((m+1)/m) by field_simp,div_pow,one_pow]
  exact one_div_le_one_div_of_le (by norm_num) g

theorem coarse (N b : ℕ) (p : 0<N) :
    tail ((N:ℝ)/(N+1)) (N*b) ≤ 16*(b+1:ℝ)*(N:ℝ)^2*(1/2)^b := by
  let z := (N:ℝ)/(N+1)
  have u : 1≤(N:ℝ) := by exact_mod_cast p
  have _h : 0<z := by dsimp [z]; positivity
  have g : z<1 := by dsimp [z]; rw [div_lt_iff (by positivity)]; linarith
  have k : 1-z=1/(N+1:ℝ) := by dsimp [z]; field_simp
  have v : z^(N*b+1) ≤ (1/2)^b := by
    rw [pow_succ,pow_mul]
    apply le_trans (mul_le_of_le_one_right (by positivity) g.le)
    exact pow_le_pow_left (by positivity) (half N p) _
  have e : 1+(N:ℝ)*b*(1-z) ≤ (b:ℝ)+1 := by
    have q := mul_le_mul_of_nonneg_left g.le (show 0≤(b:ℝ) by positivity)
    rw [k]
    rw [show (N:ℝ)*b*(1/(N+1:ℝ)) = b*z by dsimp [z];ring]
    linarith only [q]
  have a : (N+1:ℝ)^2 ≤ 4*(N:ℝ)^2 := by nlinarith
  change tail z _ ≤ _
  rw [tail,Nat.cast_mul,div_eq_mul_inv,←inv_pow,show (1-z)⁻¹=(N:ℝ)+1 by rw [k,one_div,inv_inv]]
  have o := sub_pos.mpr g
  have f := mul_le_mul (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ)≤4)) e
    (by positivity) (by positivity)
  have w := mul_le_mul f a (by positivity) (by positivity)
  exact le_trans w (le_of_eq (by ring))

theorem dyadic (l : ℕ) :
    tail (((4^l:ℕ):ℝ)/(↑(4^l:ℕ)+1)) (4^l*(8*(l+1))) ≤ (9/16)*(1/8)^l := by
  apply le_trans (coarse (4^l) (8*(l+1)) (by positivity))
  have e := bernoulli 1 (by norm_num) l
  norm_num at e
  have a : (8*((l:ℝ)+1)+1) ≤ 9*2^l := by
    have p : 0≤(l:ℝ) := by positivity
    linarith only [e,p]
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ)≤16))
      (sq_nonneg _)) (by positivity))
  rw [pow_mul (1/2:ℝ) 8,pow_succ ((1/2:ℝ)^8) l,←pow_mul (4:ℝ) l 2,mul_comm l 2,pow_mul (4:ℝ) 2 l]
  exact le_of_eq (by
    rw [show (1/8:ℝ)=2*(4^2)*(1/2)^8 by norm_num, mul_pow _ _ l, mul_pow _ _ l]
    ring)

#print axioms charge
#print axioms partial_bound
#print axioms half
#print axioms coarse
#print axioms dyadic
end
end Tails192
