import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Arithmetic and local lemmas for the extremal inverse cone. -/
namespace Tropical149
open Finset
open scoped BigOperators
noncomputable section

-- A full half-shell has an odd number of outward edges when multiplicities
-- are counted. If all active parents survive, they have even total degree.
theorem inward (r pairs parents extra : ℕ)
    (balance : 2*r+1+2*pairs+extra = 2*parents) : 1 ≤ extra := by omega

-- The shell charge may use a previously unvisited hole one step earlier.
-- Summing the inequalities with the unused charges recorded as slack gives
-- the bound even in a prefix having no missing outer tips.
theorem prefix_bound (R : ℕ) (hole waste credit : ℕ → ℕ)
    (start : credit 0 = 0)
    (step : ∀ i < R, 2 + credit (i+1) ≤ hole i + waste i + credit i) :
    2*R + credit R ≤ ∑ i ∈ range R, (hole i + waste i) := by
  induction R with
  | zero => simp [start]
  | succ n ih =>
    have h := ih (fun i hi => step i (by omega))
    have g := step n (by omega)
    rw [sum_range_succ]
    omega

def volume (m : ℕ) := ∑ r ∈ range m, (2:ℤ)*((r:ℤ)+1)^2
def pole (m : ℕ) := volume m - 2*(m:ℤ)^2 - 2*m + 5
def filled (N : ℕ) := 2*((N:ℤ)+1)^2-2
def endSize (N k : ℕ) := filled N + 2*(k:ℤ)

theorem volume_poly (m : ℕ) :
    3*volume m = (m:ℤ)*(m+1)*(2*m+1) := by
  induction m with
  | zero => simp [volume]
  | succ m ih =>
    unfold volume at *
    rw [sum_range_succ,Nat.cast_succ]
    linear_combination ih

theorem exact_budget (N : ℕ) :
    2+volume (N+1)-(2*(N:ℤ)+1) = pole (N+2) := by
  unfold pole volume
  conv => rhs; rw [sum_range_succ]
  push_cast
  ring

theorem end_range (N k : ℕ) (hk : k ≤ 2*N+3) :
    filled N ≤ endSize N k ∧ endSize N k ≤ filled (N+1) := by
  have eq : filled (N+1) = filled N + 2*(2*(N:ℤ)+3) := by
    unfold filled
    push_cast
    ring
  rw [eq,endSize]
  omega

theorem end_top (N : ℕ) :
    endSize N (2*N+3) = filled (N+1) ∧
    pole (N+3) - pole (N+2) = filled (N+1) := by
  unfold endSize filled pole volume
  rw [sum_range_succ]
  push_cast
  constructor <;> ring

theorem all_heights (h : ℕ) (hi : 8 ≤ h) :
    ∃ N k : ℕ, 2 ≤ N ∧ k ≤ 2*N+3 ∧ endSize N k = 2*(h:ℤ) := by
  induction h, hi using Nat.le_induction with
  | base => exact ⟨2,0,by decide,by decide,by decide⟩
  | succ h _ ih =>
    obtain ⟨N,k,hN,hk,eq⟩ := ih
    by_cases e : k=2*N+3
    · subst k
      rw [(end_top N).1] at eq
      refine ⟨N+1,1,by omega,by omega,?_⟩
      rw [endSize,eq]
      push_cast
      ring
    · refine ⟨N,k+1,hN,by omega,?_⟩
      unfold endSize at *
      omega

-- Each intermediate parent contributes two new sites. The number of
-- unconstrained bits before the final matching is this exponent.
def freeBits (N : ℕ) :=
  ∑ j ∈ range (N-1), (filled (j+1)-(2*((j:ℤ)+2)+1))

theorem multiplicity (N k : ℕ) (hn : 1 ≤ N) :
    freeBits N + 2*filled N + k - pole (N+2) = ((N:ℤ)+1)^2-1+k := by
  induction N, hn using Nat.le_induction with
  | base => simp [freeBits,filled,pole,volume,sum_range_succ]; ring
  | succ N hn ih =>
    have step : freeBits (N+1) = freeBits N + filled N - (2*((N:ℤ)+1)+1) := by
      unfold freeBits
      rw [Nat.succ_sub_one]
      conv => lhs; rw [← Nat.sub_add_cancel hn,sum_range_succ]
      rw [Nat.sub_add_cancel hn,Nat.cast_sub hn]
      push_cast
      ring
    rw [step, Nat.add_assoc N 1 2]
    have hp := (end_top N).2
    unfold filled at *
    push_cast at *
    linear_combination ih - hp

-- U = arm 0, J = arm 1, already specialized to pair weight 2.
def arm (e : ℤ) : ℕ → ℤ
  | 0 => 1+2*e
  | 1 => 3+4*e
  | n+2 => arm e (n+1)+2*arm e n

theorem arm_closed (e : ℤ) (n : ℕ) :
    3*arm e n = (4+6*e)*2^n-(-1)^n := by
  refine Nat.twoStepInduction (P:=fun j => 3*arm e j = (4+6*e)*2^j-(-1)^j) ?_ ?_
    (fun n h g => ?_) n
  · simp only [arm]; ring
  · simp only [arm]; ring
  · simp only [Nat.succ_eq_add_one,arm,pow_succ] at h g ⊢
    linear_combination 2*h+g

def center (l a r b : ℤ) := l*r+2*(a*r+l*b+a*b)

theorem center_scale (l a r b : ℤ) :
    9*center l a r b = center (3*l) (3*a) (3*r) (3*b) := by unfold center; ring

def left (n : ℕ) := center (arm 1 (n+2)) (arm 1 (n+1)) (arm 0 (n+2)) (arm 0 (n+1))
def right (n : ℕ) := center (arm 0 (n+1)) (arm 0 n) (arm 0 (n+2)) (arm 0 (n+1))

theorem sign_square (n : ℕ) : ((-1:ℤ)^n)^2 = 1 := by
  rw [← pow_mul,mul_comm, pow_mul]
  norm_num

theorem boundary (n : ℕ) :
    let a := (2:ℤ)^(n+2)
    let b := (-1:ℤ)^(n+2)
    9*left n = 140*a^2+14*a*b-1 ∧ 9*right n = 28*a^2-2*a*b+1 := by
  dsimp only [left,right]
  rw [center_scale,center_scale]
  simp only [arm_closed,center,pow_succ]
  constructor
  · linear_combination -(sign_square n)
  · linear_combination sign_square n

theorem local_weights (t : ℝ) (hp : 0 < t) (ht : t < 1) :
    let c := (1+t^2)/(1-t^2)
    let d := 2*t/(1-t^2)
    c * (2*t/(1+t^2)) = d ∧
    (1-t^2)/(1-t^2) = 1 ∧
    (1+t^2)/(2*t)+(1-t^2)/(2*t)=1/t := by
  dsimp only
  have le : 0 < 1-t^2 := by nlinarith
  have gt : 0 < 1+t^2 := by nlinarith
  constructor
  · field_simp [hp.ne', gt.ne', le.ne']; ring
  constructor
  · exact div_self le.ne'
  · field_simp [hp.ne', gt.ne', le.ne']; ring

theorem bulk_gap (g g' a : ℝ) (hg : 0 < g) (mon : g' ≤ g) :
    (a+2*g)-(a+g') = 2*g-g' ∧ 0 < (a+2*g)-(a+g') := by constructor <;> linarith


-- Geometry of every forced consecutive pair in either half-plane.
def ab (y : ℤ) := if y < 0 then -y else y
def par (y : ℤ) := if y < 0 then y+1 else y
def site (r y : ℤ) := (r-ab y,y)
def near (p q : ℤ × ℤ) := ab (q.1-p.1) + ab (q.2-p.2) = 1

theorem pair_step (r y : ℤ) (r2 : 2 ≤ r) (lo : 1-r ≤ y) (hi : y ≤ r-1) :
    2-r ≤ par y ∧ par y ≤ r-1 ∧
    near (site (r-1) (par y)) (site r y) ∧
    near (site (r-1) (par y)) (site r (y+1)) := by
  by_cases h : y<0
  · have h' : ab (y+1) = -(y+1) := by unfold ab; split <;> omega
    simp only [near,site,par,if_pos h,h']
    unfold ab
    split_ifs <;> omega
  · have h' : ab (y+1) = y+1 := by unfold ab; split <;> omega
    simp only [near,site,par,if_neg h,h']
    unfold ab
    split_ifs <;> omega

theorem pair_unique (y z : ℤ) (gap : y+2 ≤ z) : par y < par z := by
  unfold par
  split_ifs <;> omega

theorem cover_shell (r y : ℤ) (lo : 1-r ≤ y) (hi : y ≤ r) :
    ∃! k : ℤ, 0 ≤ k ∧ k < r ∧ (y=1-r+2*k ∨ y=2-r+2*k) := by
  refine ⟨(y+r-1)/2, by omega, ?_⟩
  intro k hk
  omega

theorem terminal_parity (s : ℤ) (e : ℕ) (hs : 2*s = e+1) :
    (-1:ℤ)^e = -1 := by
  have odd : e%2 = 1 := by omega
  have form : e=2*(e/2)+1 := by omega
  conv => lhs; rw [form,pow_succ,pow_mul]
  norm_num

#print axioms pair_step
#print axioms pair_unique
#print axioms cover_shell
#print axioms terminal_parity

#print axioms inward
#print axioms prefix_bound
#print axioms volume_poly
#print axioms exact_budget
#print axioms end_range
#print axioms end_top
#print axioms all_heights
#print axioms multiplicity
#print axioms arm_closed
#print axioms boundary
#print axioms local_weights
#print axioms bulk_gap
end
end Tropical149
