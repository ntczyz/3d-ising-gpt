import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! The relative quadratic correction for the degree-four spectral cluster.
The argument here begins with a finite-dimensional reduction to jet data.
The reduction from the physical transfer operator and the lattice counts
are documented separately in Band188.md and Band188.py. -/

namespace Band188
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (H B : V →ₗ[ℝ] V) (v d e : V)

/-- Coefficients of (I + tH + t² B)^m (v + t d + t² e) modulo t³. -/
def power : ℕ → V × V × V
  | 0 => (v,d,e)
  | m+1 =>
    let a := power m
    (a.1, a.2.1 + H a.1, a.2.2 + H a.2.1 + B a.1)

theorem const_term (m : ℕ) : (power H B v d e m).1 = v := by
  induction m with
  | zero => rfl
  | succ _ ih => exact ih

theorem linear_term (m : ℕ) (L : V →ₗ[ℝ] ℝ) :
    L (power H B v d e m).2.1 = L d + m * L (H v) := by
  induction m with
  | zero => simp [power]
  | succ m ih =>
    rw [power]
    simp only [map_add, const_term, ih, Nat.cast_succ]
    ring

theorem quad_term (m : ℕ) (L : V →ₗ[ℝ] ℝ) :
    L (power H B v d e m).2.2 = L e + m * (L (H d) + L (B v))
      + m * ((m : ℝ) - 1) / 2 * L (H (H v)) := by
  induction m with
  | zero => simp [power]
  | succ m ih =>
    have first := linear_term H B v d e m (L.comp H)
    simp only [LinearMap.comp_apply] at first
    rw [power]
    simp only [map_add, const_term, ih, first, Nat.cast_succ]
    ring

variable (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- t² coefficient of the two-end pairing. -/
def coeff (m : ℕ) : ℝ :=
  let a := power H B v d e m
  P v a.2.2 + P d a.2.1 + P e a.1

theorem extract (sym : ∀ a b, P a b = P b a)
    (adj : ∀ a b, P a (H b) = P (H a) b) (m : ℕ) :
    coeff H B v d e P m = P d d + 2*P v e +
      m * (2 * P (H v) d + P v (B v)) +
      m * ((m:ℝ)-1)/2 * P (H v) (H v) := by
  unfold coeff
  simp only [quad_term, linear_term, const_term]
  rw [adj v d, adj v (H v), sym d (H v), sym e v]
  ring

#print axioms const_term
#print axioms linear_term
#print axioms quad_term
#print axioms extract
end
end Band188

