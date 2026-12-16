import Return189
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A norm certificate for the cubic nonbacktracking walk bound.
The finite binomial sum uses Return189.finite_bound. The combinatorial
interpretation of the nonbacktracking and polymer transforms is given
in Radius189.md. -/
namespace Radius189
open Return189 Finset
open scoped BigOperators
noncomputable section
def X : ℝ := 99/500
def B : ℝ := 25/24
def r : ℝ := 594/3125
def w : ℝ := (a:ℝ)/b

theorem link : X=r*B ∧ w=(X/(1+5*X^2))^2 ∧ 0<w ∧ 36*w<1 := by
  norm_num [w,a,b,X,r,B]

theorem ge (n : ℕ) :
    (b:ℝ)*poly n/(b:ℝ)^n=∑ i ∈ range n,(ret i:ℝ)*w^i := by
  have h : (b:ℝ)≠0 := by norm_num [b]
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [sum_range_succ,← ih,poly,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
        pow_succ,w,div_pow]
    field_simp
    ring

theorem cap :
    (∑ i ∈ range 96,(ret i:ℝ)*w^i)+(ret 96:ℝ)*w^96/(1-36*w) ≤ 143/100 := by
  have g : (gap:ℝ)=(b:ℝ)-36*a := by
    unfold gap
    rw [Nat.cast_sub (le_of_lt gap_pos)]
    push_cast
    rfl
  have g0 : 0<(gap:ℝ) := by norm_num [gap,a,b]
  have h : 0<(b:ℝ) := by norm_num [b]
  have i : 100*((gap:ℝ)*poly 96+(ret 96:ℝ)*(a:ℝ)^96) ≤
      143*(gap:ℝ)*(b:ℝ)^95 := by exact_mod_cast finite_bound
  have q : 1-36*w=(gap:ℝ)/b := by rw [g,w]; field_simp
  rw [←ge,q,w,div_pow]
  calc
    _ = ((gap:ℝ)*poly 96+(ret 96:ℝ)*(a:ℝ)^96)/((gap:ℝ)*(b:ℝ)^95) := by
      field_simp
      ring
    _ ≤ _ := by
      rw [div_le_div_iff (by positivity) (by norm_num)]
      linarith only [i]

theorem summation (f : ℕ → ℝ) (early : ∀ n, n≤96 → f n=(ret n:ℝ)*w^n)
    (step : ∀ n, 96≤n → f (n+1) ≤ 36*w*f n)
    (pos : ∀ n, 0≤f n) (l : ℕ) :
    (∑ i ∈ range l,f i) ≤ 143/100 := by
  have h := cap
  have e : ∑ i ∈ range 96, f i = ∑ i ∈ range 96,(ret i:ℝ)*w^i :=
    sum_congr rfl fun i hi => early i (Nat.le_of_lt (mem_range.mp hi))
  have g := sub_pos.mpr link.2.2.2
  rw [←e,←early 96 le_rfl] at h
  by_cases small : l≤96
  · refine le_trans ?_ (le_trans (le_add_of_nonneg_right (div_nonneg (pos 96) g.le)) h)
    exact sum_le_sum_of_subset_of_nonneg (range_mono small) (fun i _ _ => pos i)
  have lower : 96≤l := by omega
  have ind : ∀ n, 96≤n → (∑ i ∈ range n,f i)+ f n/(1-36*w) ≤ 143/100 := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact h
    | succ n hn ih =>
      rw [sum_range_succ,add_assoc]
      apply le_trans _ ih
      apply add_le_add_left
      rw [le_div_iff g]
      have t := step n hn
      have d := div_mul_cancel₀ (f (n+1)) g.ne'
      linarith
  exact le_trans (le_add_of_nonneg_right (div_nonneg (pos l) g.le)) (ind l lower)

def closed (s : ℝ) := (1-X^2)/(1+5*X^2)*s
def cyclic (s : ℝ) := (1-5*X^2)/(1-X^2)*(closed s-1)

theorem smallCycles (s : ℝ) (hs : s≤143/100) : cyclic s ≤ 1/8 := by
  norm_num [cyclic,closed,X]
  linarith

theorem boundary (c u : ℝ) (hc : c≤1/8) (step : u≤c/(3*B)) :
    0<1-u ∧ 1/(1-u)≤B := by
  unfold B
  norm_num [B] at step
  have h : 0<1-u := by linarith
  refine ⟨h,(div_le_iff h).2 ?_⟩
  linarith

theorem nearest (c v : ℝ) (hc : c≤1/8) (step : v≤B*c/(6*X)) :
    r*v ≤ 1/48 ∧ (r+v)/(1-r*v) ≤ 26701753/87243750 := by
  norm_num [B,X,r] at *
  have p : 0<1-594/3125*v := by linarith
  constructor
  · linarith
  · rw [div_le_iff p]
    linarith

#print axioms link
#print axioms ge
#print axioms cap
#print axioms summation
#print axioms smallCycles
#print axioms boundary
#print axioms nearest
end
end Radius189
