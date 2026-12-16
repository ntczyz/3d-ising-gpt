import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

/-! A finite-order recurrence on the transfer quotient. t can be a formal parameter.
No spectrum, finite dimension, analyticity or diagonalization is assumed. -/
namespace Transfer188

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def wave (Q : V →ₗ[R] V) (v : V) : ℕ → V
  | 0 => v
  | n+1 => Q (wave Q v n)

def dif {A : Type*} [AddCommGroup A] (f : ℕ → A) : ℕ → ℕ → A
  | 0, n => f n
  | k+1, n => dif f k n - dif f k (n+1)

theorem advance (Q : V →ₗ[R] V) (v : V) (k n : ℕ) :
    dif (wave Q v) k (n+1) = Q (dif (wave Q v) k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [dif, map_sub]
    rw [← ih, ← ih]

variable (t : R) (Q P X Y : V →ₗ[R] V)

/-- Q = P + t X and (I-P) Q = t² Y. The first identity is on the
quotient with the empty Walsh coordinate removed. -/
structure Split : Prop where
  atZero : ∀ u, Q u = P u + t • X u
  upper : ∀ u, Q u - P (Q u) = (t*t) • Y u

def oneStep (u : V) := t • Y u - X (Q u)

theorem orderOne (h : Split t Q P X Y) (u : V) :
    Q u - Q (Q u) = t • oneStep t Q X Y u := by
  rw [h.atZero (Q u), ← sub_sub, h.upper, mul_smul, oneStep, smul_sub]

theorem orderTwo (h : Split t Q P X Y) (u : V) :
    let v := Q u - Q (Q u)
    v - Q v = (t*t) • (Y (u - Q u) - X (oneStep t Q X Y u)) := by
  dsimp only
  rw [← map_sub Q u (Q u), h.atZero (Q (u - Q u)), ← sub_sub, h.upper,
      map_sub Q u (Q u), orderOne t Q P X Y h u, map_smul, smul_sub, mul_smul, mul_smul]

theorem two_more (h : Split t Q P X Y) (v : V) (n k : ℕ) :
    let u := dif (wave Q v) k n
    dif (wave Q v) (k+2) (n+1) =
      (t*t) • (Y (u - Q u) - X (oneStep t Q X Y u)) := by
  dsimp only
  rw [dif, advance Q v (k+1) (n+1), dif,
      advance Q v k (n+1), advance Q v k n]
  exact orderTwo t Q P X Y h _

theorem polynomial_tail (h : Split t Q P X Y) (v : V) (r n : ℕ) :
    ∃ z : V, dif (wave Q v) (2*r+1) (n+r+1) = t^(2*r+1) • z := by
  induction r with
  | zero =>
    refine ⟨oneStep t Q X Y (wave Q v n), ?_⟩
    change Q (wave Q v n) - Q (Q (wave Q v n)) = t^1 • _
    rw [pow_one]
    exact orderOne t Q P X Y h _
  | succ r ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨Y (z - Q z) - X (oneStep t Q X Y z), ?_⟩
    rw [show 2*(r+1)+1=2*r+1+2 by omega, ← Nat.add_assoc n r 1, two_more t Q P X Y h v (n+r+1), hz]
    simp only [oneStep, map_smul, ← smul_sub, smul_comm t (t^(2*r+1))]
    rw [pow_add t (2*r+1) 2, pow_two, mul_comm _ (t*t), mul_smul (t*t) (t^(2*r+1))]

theorem dif_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : ℕ → A) (l : A →+ B) (k n : ℕ) :
    dif (fun j => l (f j)) k n = l (dif f k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [dif, ih, ih, dif, map_sub]

theorem annihilate {A : Type*} [AddCommGroup A] (h : Split t Q P X Y)
    (v : V) (r n : ℕ) (l : V →+ A) (cut : ∀ z, l (t^(2*r+1) • z) = 0) :
    dif (fun j => l (wave Q v j)) (2*r+1) (n+r+1) = 0 := by
  obtain ⟨z,hz⟩ := polynomial_tail t Q P X Y h v r n
  rw [dif_map, hz, cut]

#print axioms orderTwo
#print axioms polynomial_tail
#print axioms annihilate
end Transfer188
