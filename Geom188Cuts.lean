import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite sections for two marked horizontal bonds.
Vertices are the incident sites only. E indexes edge occurrences, so multiple
edges in a product of even subgraphs need no special cases. -/
namespace Geom188
open Finset
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

section span
variable (s t : E → V)

def degree (v : V) : ℕ :=
  ∑ e, ((if s e = v then 1 else 0) + (if t e = v then 1 else 0))

def cutConnected : Prop :=
  ∀ (p : V → Prop), (∃ x, p x) → (∃ y, ¬ p y) → ∃ e, ¬ (p (s e) ↔ p (t e))

def cross (p : V → Prop) [DecidablePred p] (e : E) : ℕ :=
  if p (s e) ↔ p (t e) then 0 else 1

theorem incidence (p : V → Prop) [DecidablePred p] :
    (∑ v, if p v then degree s t v else 0) =
      (∑ e, cross s t p e) + 2 * (∑ e, if p (s e) ∧ p (t e) then 1 else 0) := by
  calc
    _ = ∑ v, ∑ e, ((if s e = v then (if p v then 1 else 0) else 0) +
        (if t e = v then (if p v then 1 else 0) else 0)) := by
      refine sum_congr rfl ?_
      intro v _
      by_cases h : p v <;> simp [degree, h]
    _ = _ := by
      rw [sum_comm, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro e _
      rw [sum_add_distrib]
      simp only [sum_ite_eq, mem_univ, if_true]
      by_cases a : p (s e) <;> by_cases b : p (t e) <;> simp [cross, a, b]

theorem cut_ge_two (p : V → Prop) [DecidablePred p]
    (even : ∀ v, ∃ k, degree s t v = 2*k) (conn : cutConnected s t)
    (hp : ∃ x, p x) (hn : ∃ y, ¬p y) :
    2 ≤ ∑ e, cross s t p e := by
  obtain ⟨e,he⟩ := conn p hp hn
  have h : 1 ≤ ∑ d, cross s t p d := by
    suffices cross s t p e ≤ ∑ d, cross s t p d by simpa [cross,he] using this
    exact single_le_sum (f := cross s t p) (fun _ _ => Nat.zero_le _) (mem_univ e)
  choose k hk using even
  have hh := incidence s t p
  have heq : (∑ v, if p v then degree s t v else 0) =
      2*(∑ v, if p v then k v else 0) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro v _
    by_cases hv : p v <;> simp [hv,hk]
  omega

def hop (a b : ℕ) := (a-b)+(b-a)

def reaches (u : V → ℕ) (a : ℕ) := (∃ x, u x = 0) ∧ (∃ y, a ≤ u y)

theorem one_cross (u : V → ℕ) (a : ℕ) (e : E)
    (unit : hop (u (s e)) (u (t e)) ≤ 1) :
    (∑ i ∈ range a, cross s t (fun v => u v ≤ i) e) ≤ hop (u (s e)) (u (t e)) := by
  let x := u (s e)
  let y := u (t e)
  change hop x y ≤ 1 at unit
  calc
    _ ≤ ∑ i ∈ range a, (if i = min x y then hop x y else 0) := by
      refine sum_le_sum ?_
      intro i _
      change (if x ≤ i ↔ y ≤ i then 0 else 1) ≤ _
      unfold hop at *
      split <;> split <;> omega
    _ ≤ hop x y := by rw [sum_ite_eq']; split <;> omega

theorem projection (u : V → ℕ) (a : ℕ)
    (even : ∀ v, ∃ k, degree s t v = 2*k) (conn : cutConnected s t)
    (hu : reaches u a) (unit : ∀ e, hop (u (s e)) (u (t e)) ≤ 1) :
    2*a ≤ ∑ e, hop (u (s e)) (u (t e)) := by
  calc
    _ = ∑ _i ∈ range a, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ range a, ∑ e, cross s t (fun v => u v ≤ i) e := by
      refine sum_le_sum ?_
      intro i hi
      have h := mem_range.mp hi
      obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hu
      exact cut_ge_two s t _ even conn ⟨x, by omega⟩ ⟨y, by omega⟩
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum (fun e _ => one_cross s t u a e (unit e))

/-- No embedding or simple-graph assumption is needed. Each edge changes
one coordinate by exactly one. The span in z may exceed n on either end. -/
theorem support_cutoff (x y z : V → ℕ) (i j n r : ℕ)
    (even : ∀ v, ∃ k, degree s t v = 2*k) (conn : cutConnected s t)
    (hx : reaches x (1+i)) (hy : reaches y j) (hz : reaches z n)
    (unit : ∀ e, hop (x (s e)) (x (t e)) + hop (y (s e)) (y (t e)) +
        hop (z (s e)) (z (t e)) = 1)
    (budget : Fintype.card E ≤ 2*n + 2*r + 2) : i+j ≤ r := by
  have hX := projection s t x (1+i) even conn hx (fun e => by have h := unit e; omega)
  have hY := projection s t y j even conn hy (fun e => by have h := unit e; omega)
  have hZ := projection s t z n even conn hz (fun e => by have h := unit e; omega)
  have eq := sum_congr (s₁ := (univ : Finset E)) rfl (fun e _ => unit e)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at eq
  omega

/-- Two distinct marked derivatives reduce total degree by two. The prefactor
(1-t²)² can only increase the remaining degree. -/
theorem marked_budget (m n r j : ℕ) (order : 2*n + 2*r = m - 2 + 2*j) :
    m ≤ 2*n + 2*r + 2 := by omega

end span

#print axioms incidence
#print axioms cut_ge_two
#print axioms projection
#print axioms support_cutoff
#print axioms marked_budget
end Geom188
