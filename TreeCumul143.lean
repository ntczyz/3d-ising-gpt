import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TreeCumul143
open scoped BigOperators

/-- An index k denotes a set partition having k+1 blocks. -/
def weight (k : ℕ) : ℤ := (-1:ℤ)^k * (k.factorial : ℤ)

theorem cancel_insert (k : ℕ) : (k+1:ℤ)*weight k+weight (k+1)=0 := by
  simp only [weight,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

/-- The newly added largest atom may enter any old block, or its own new block.
Equal sizes are retained with multiplicity, one count per labeled partition. -/
def extend (k : ℕ) := List.replicate (k+1) k ++ [k+1]
def counts : ℕ → List ℕ
  | 0 => [0]
  | n+1 => (counts n).bind extend
def mass (l : List ℕ) : ℤ := (l.map weight).sum

theorem mass_add (u v : List ℕ) : mass (u++v)=mass u+mass v := by simp [mass]
theorem mass_replicate (k n : ℕ) : mass (List.replicate n k) = (n:ℤ)*weight k := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [mass,List.map_cons,List.sum_cons]
    change weight k + mass (List.replicate n k) = _
    rw [ih,Nat.cast_succ]
    ring
theorem mass_extend (k : ℕ) : mass (extend k)=0 := by
  rw [extend,mass_add,mass_replicate]
  simpa [mass,Nat.cast_succ] using cancel_insert k
theorem mass_bind (l : List ℕ) : mass (l.bind extend)=0 := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    change mass (extend k ++ ks.bind extend)=0
    rw [mass_add,mass_extend,ih,add_zero]

/-- Möbius coefficient is one for one connected component, zero for all larger counts. -/
theorem connected_selector (n : ℕ) : mass (counts n)=if n=0 then 1 else 0 := by
  cases n with
  | zero => decide
  | succ n => simpa only [counts,Nat.succ_ne_zero,if_false] using mass_bind (counts n)

/-- A certificate of reaching all split vertices by successive graph edges.
The list records the oriented discovery edges; already visited ends are allowed. -/
inductive Discover {S : Type*} [DecidableEq S] (root : S) :
    List (S × S) → Finset S → Prop
  | start : Discover root [] {root}
  | step {l A} (h : Discover root l A) (x y : S) (hx : x ∈ A) :
      Discover root ((x,y)::l) (insert y A)

theorem discover_bound {S : Type*} [DecidableEq S] {r : S} {l A}
    (h : Discover r l A) : A.card ≤ l.length+1 := by
  induction h with
  | start => simp
  | @step l A _ x y _ ih =>
    have hin := Finset.card_insert_le y A
    simp only [List.length_cons]
    omega

/-- If a connected split graph has at most |V|-1 edges, every nonempty vertex
fiber has exactly one block. This is the tree-specific linked-partition step. -/
theorem unsplit {V : Type*} [Fintype V] [DecidableEq V] (b : V → ℕ)
    (positive : ∀ i, 1 ≤ b i) (r : Σ i, Fin (b i))
    (l : List ((Σ i, Fin (b i)) × (Σ i, Fin (b i))))
    (connected : Discover r l Finset.univ) (budget : l.length+1 ≤ Fintype.card V) :
    ∀ i, b i=1 := by
  have bd := le_trans (discover_bound connected) budget
  simp only [Finset.card_univ,Fintype.card_sigma,Fintype.card_fin] at bd
  intro i
  by_contra h
  have strict : (∑ _ : V, (1:ℕ)) < ∑ j, b j :=
    Finset.sum_lt_sum (fun j _ => positive j)
      ⟨i,Finset.mem_univ i,by have := positive i; omega⟩
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at strict
  omega

/-- Numerator surviving after removing the simple pole of one three-arm tree. -/
theorem six_residue : (-4*(-1:ℚ)^2*((-1:ℚ)^2+(-1)+1))/((-1:ℚ)-1)^5 = 1/8 ∧
    4*(1/8:ℚ)=1/2 := by norm_num

/-- Exact polynomial identity clearing the common denominator of 36 extended
three-arm trees and one four-arm tree, leaving a regular quotient at -1.
The four-edge path has no pole there. -/
theorem eight_primary_identity (u : ℚ) :
    16*(36*(-4*u^2*(2*u^2+3*u+2)*(u^4+5*u^3+9*u^2+5*u+1)) +
      2*u^2*(u^2+4*u+1)*(u-1)^4) =
    (26-39*(u+1)+5*(u+1)^2)*(u-1)^7 -
    (5*u^6+4497*u^5+16746*u^4+16466*u^3+4665*u^2-51*u+8)*(u+1)^3 := by ring

theorem alternating_constants :
    (1/32-3/64+1/64:ℚ)=0 ∧ (1/2-3/4-1/4:ℚ)= -1/2 := by norm_num

#print axioms connected_selector
#print axioms unsplit
#print axioms six_residue
#print axioms eight_primary_identity
end TreeCumul143
