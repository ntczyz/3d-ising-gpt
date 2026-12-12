import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace Fold150

/-- At every vertex keep only monomials square-free in the incident
variables. The two children already carry a distinct incoming edge each. -/
theorem branch_cancel {R : Type*} [CommRing R] (x a b : R)
    (hx : x^2=0) (ha : a^2=0) (hb : b^2=0) :
    (1+x*a+x*b+a*b)*(x+a+b-2*x*a*b) = x+a+b+x*a*b := by
  linear_combination (a+b-2*a^2*b-2*a*b^2)*hx + (x+b-2*x*b^2)*ha + (x+a)*hb

theorem message_identity {R : Type*} [CommRing R] (x a b : R) :
    (1+x)*(1+a)*(1+b)+(1-x)*(1-a)*(1-b) = 2*(1+x*a+x*b+a*b) ∧
    (1+x)*(1+a)*(1+b)-(1-x)*(1-a)*(1-b) = 2*(x+a+b+x*a*b) := by
  constructor <;> ring

theorem lift_edge {R : Type*} [CommRing R] (u v : R) (h : u^2=0) :
    (u*v)^2=0 := by rw [mul_pow,h,zero_mul]

theorem final_leaf {R : Type*} [CommRing R] (x a : R) :
    (1+x)*(1+a)+(1-x)*(1-a)=2*(1+x*a) := by ring

inductive Tree where
  | leaf
  | fork (a b : Tree)

def Tree.forks : Tree → ℕ
  | .leaf => 0
  | .fork a b => a.forks+b.forks+1

def Tree.size : Tree → ℕ
  | .leaf => 1
  | .fork a b => a.size+b.size+1

def Tree.lead : Tree → ℤ
  | .leaf => 1
  | .fork a b => -2*a.lead*b.lead

theorem tree_rule (T : Tree) : T.size=2*T.forks+1 ∧ T.lead=(-2:ℤ)^T.forks := by
  induction T with
  | leaf => simp [Tree.size,Tree.forks,Tree.lead]
  | fork a b ha hb =>
    constructor
    · simp only [Tree.size,Tree.forks,ha.1,hb.1]
      omega
    · simp only [Tree.lead,Tree.forks,ha.2,hb.2,pow_succ,pow_add]
      ring

def comb : ℕ → Tree
  | 0 => .leaf
  | k+1 => .fork .leaf (comb k)

theorem comb_forks (k : ℕ) : (comb k).forks=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [comb,Tree.forks,ih]

-- k=n-1 forks, plus the extra leaf used to take the final logarithm.
theorem comb_result (k : ℕ) :
    (comb k).size+1=2*(k+1) ∧
    ((comb k).size+1)+(comb k).size=4*(k+1)-1 ∧
    (comb k).lead=(-2:ℤ)^k ∧ (comb k).lead ≠ 0 := by
  have h := tree_rule (comb k)
  rw [comb_forks] at h
  refine ⟨by omega,by omega,h.2,?_⟩
  rw [h.2]
  exact pow_ne_zero _ (by decide)

-- Each interior x-coordinate has one tooth, alternating above/below.
def row (x : ℤ) (tooth : Bool) : ℤ :=
  if tooth then (if x%2=0 then 1 else -1) else 0

theorem row_injective (x : ℤ) (a b : Bool) :
    row x a = row x b ↔ a=b := by
  cases a <;> cases b <;> simp [row] <;> split <;> decide

theorem induced_comb (x y : ℤ) (a b : Bool) :
    |x-y|+|row x a-row y b|=1 ↔
      (a=false ∧ b=false ∧ |x-y|=1) ∨ (x=y ∧ a≠b) := by
  cases a <;> cases b <;> simp [row] <;> split_ifs <;>
    simp only [abs_eq_max_neg] <;> omega

-- For k>=2, a monomial with all k distinct boundary sources uses at
-- least k vertical factors and at least k-1 interior pair factors.
theorem edge_budget (k vertical internal : ℕ)
    (hv : k ≤ vertical) (hi : k ≤ internal+1) (hk : 0 < k) :
    2*k-1 ≤ vertical+internal ∧ (vertical+internal=2*k-1 → vertical=k ∧ internal+1=k) := by
  omega

#print axioms branch_cancel
#print axioms message_identity
#print axioms lift_edge
#print axioms final_leaf
#print axioms tree_rule
#print axioms comb_result
#print axioms row_injective
#print axioms induced_comb
#print axioms edge_budget
end Fold150
