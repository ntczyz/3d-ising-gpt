import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! X denotes a formal Laplacian variable. Actual finite-matrix specialization
can identify distinct powers. The degree statement here precedes specialization. -/
namespace CliffordFrontier
noncomputable section
open Polynomial
abbrev P := Polynomial (ZMod 2)

def front : ℕ → P
  | 0 => 0
  | 1 => X
  | n+2 => X * front (n+1) + front n

theorem degree_step (n : ℕ) :
    (front n).natDegree = n ∧
      (front (n+1)).Monic ∧ (front (n+1)).natDegree = n+1 := by
  induction n with
  | zero => simp [front, monic_X]
  | succ n ih =>
    obtain ⟨hd, hm, hs⟩ := ih
    have hx : (X * front (n+1)).natDegree = n+1+1 := by
      rw [natDegree_X_mul hm.ne_zero, hs]
    have hlt : (front n).natDegree < (X * front (n+1)).natDegree := by
      rw [hd, hx]
      omega
    exact ⟨hs, (monic_X.mul hm).add_of_left (degree_lt_degree hlt),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans hx⟩

def step (s : P × P) : P × P :=
  (s.1 + X * s.2, s.2 + (s.1 + X * s.2))

def orbit : ℕ → P × P
  | 0 => (0, 1)
  | n+1 => step (orbit n)

theorem step_twice (s : P × P) :
    (step (step s)).1 = X * (step s).1 + s.1 := by
  simp only [step, mul_add]
  have cancel : X * s.2 + X * s.2 = 0 := CharTwo.add_self_eq_zero _
  calc
    _ = (X * s.2 + X * s.2) + (X * (s.1 + X * s.2) + s.1) := by ring
    _ = _ := by rw [cancel, zero_add]; ring

theorem orbit_front (n : ℕ) : (orbit n).1 = front n := by
  induction n using Nat.twoStepInduction with
  | H1 => rfl
  | H2 => simp [orbit, step, front]
  | H3 n hi hj =>
    change (step (step (orbit n))).1 = X * front (n+1) + front n
    rw [step_twice, hi]
    exact congrArg (fun x : P => X * x + front n) hj

#print axioms degree_step
#print axioms orbit_front

section ColumnGeometry
variable {B : Type*} [AddMonoid B]
abbrev Columns (B : Type*) := ℤ → B

/-- Side maps can omit bonds at an open boundary. The centre map contains
all within-column bonds and the degree-parity diagonal. -/
def localL (lo same hi : ℤ → B → B) (b : Columns B) (x : ℤ) : B :=
  lo x (b (x-1)) + same x (b x) + hi x (b (x+1))

def labelStep (lo same hi : ℤ → B → B) (s : Columns B × Columns B) :
    Columns B × Columns B :=
  let a' := fun x => s.1 x + localL lo same hi s.2 x
  (a',fun x => s.2 x + a' x)

def boundedAbove (s : Columns B × Columns B) (k : ℤ) : Prop :=
  ∀ x, k < x → s.1 x = 0 ∧ s.2 x = 0

theorem oneColumn (lo same hi : ℤ → B → B) (hl : ∀ x, lo x 0 = 0)
    (hc : ∀ x, same x 0 = 0) (hr : ∀ x, hi x 0 = 0)
    (s : Columns B × Columns B) (k : ℤ) (h : boundedAbove s k) :
    boundedAbove (labelStep lo same hi s) (k+1) ∧
    (labelStep lo same hi s).1 (k+1) = lo (k+1) (s.2 k) ∧
    (labelStep lo same hi s).2 (k+1) = lo (k+1) (s.2 k) := by
  constructor
  · intro x hx
    have ha := h x (by omega)
    have hb := h (x-1) (by omega)
    have hd := h (x+1) (by omega)
    simp [labelStep, localL, ha, hb, hd, hl, hc, hr]
  · have ha := h (k+1) (by omega)
    have hd := h (k+1+1) (by omega)
    simp [labelStep, localL, ha, hd, hc, hr]

/-- Through N intact left bonds, a right-moving boundary column is copied
exactly at every time 1..N; all columns beyond the front stay zero.
Works for arbitrary height, column maps, and finite open ends. -/
theorem intactFront (lo same hi : ℤ → B → B) (hl : ∀ x, lo x 0 = 0)
    (hc : ∀ x, same x 0 = 0) (hr : ∀ x, hi x 0 = 0)
    (s : Columns B × Columns B) (k : ℤ) (h : boundedAbove s k)
    (N : ℕ) (intact : ∀ j : ℕ, j < N → ∀ v, lo (k+j+1) v = v)
    (n : ℕ) (hn : n ≤ N) :
    let t := (labelStep lo same hi)^[n] s
    boundedAbove t (k+n) ∧ t.2 (k+n) = s.2 k ∧
      (0 < n → t.1 (k+n) = s.2 k) := by
  dsimp only
  induction n with
  | zero => simpa using h
  | succ j ih =>
    have hj : j < N := by omega
    obtain ⟨hs, hb, _⟩ := ih (by omega)
    obtain ⟨ht, hA, hB⟩ := oneColumn lo same hi hl hc hr _ _ hs
    rw [intact j hj, hb] at hA hB
    simp only [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc]
    exact ⟨ht, hB, fun _ => hA⟩

#print axioms intactFront

theorem distinctFront (lo same hi : ℤ → B → B) (hl : ∀ x, lo x 0 = 0)
    (hc : ∀ x, same x 0 = 0) (hr : ∀ x, hi x 0 = 0)
    (s : Columns B × Columns B) (k : ℤ) (h : boundedAbove s k)
    (seed : s.2 k ≠ 0) (N : ℕ)
    (intact : ∀ j : ℕ, j < N → ∀ v, lo (k+j+1) v = v)
    (m n : ℕ) (hmn : m < n) (hn : n ≤ N) :
    ((labelStep lo same hi)^[m] s).2 ≠ ((labelStep lo same hi)^[n] s).2 := by
  have hm := intactFront lo same hi hl hc hr s k h N intact m (by omega)
  have hnext := intactFront lo same hi hl hc hr s k h N intact n hn
  have hz := (hm.1 (k+n) (by omega)).2
  intro eqn
  rw [eqn, hnext.2.1] at hz
  exact seed hz

#print axioms distinctFront
end ColumnGeometry
end
end CliffordFrontier
