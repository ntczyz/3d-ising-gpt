import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
namespace BesselShift99

-- At a simple zero of f=I₀(2s), its ODE gives s f''=-f'.
-- For F=f² and G=s F'+s²(F''/2-4F), the constants resulting
-- from ordinary differentiation at the zero are checked here.
theorem jet (s p q : ℂ) (ode : s*q = -p) :
    s*(6*p*q) = -6*p^2 ∧
    2*s*(2*p^2) + s^2*(6*p*q)/2 = s*p^2 := by
  constructor
  · calc
      s*(6*p*q) = 6*p*(s*q) := by ring
      _ = _ := by rw [ode]; ring
  · calc
      _ = 4*s*p^2 + 3*s*p*(s*q) := by ring
      _ = _ := by rw [ode]; ring

-- Multiply the Taylor coefficients by s to avoid division.
-- α is the displacement on the scale d^{-1/2}; the next displacement
-- is β=-s on the scale d^{-1}.
theorem displacements (s p α : ℂ) (h : α^2 = -s^2) :
    p^2*α^2+s^2*p^2=0 ∧
    2*s*p^2*α*(-s)-p^2*α^3+s^2*p^2*α=0 := by
  constructor
  · rw [h]; ring
  · calc
      _ = -p^2*α*(s^2+α^2) := by ring
      _ = _ := by rw [h]; ring

theorem next_jet (r p : ℂ) (hr : r ≠ 0) :
    let f₂ := -p/r
    let f₃ := (4*r*p-2*f₂)/r
    let F₂ := 2*p^2
    let F₃ := 6*p*f₂
    let F₄ := 6*f₂^2+8*p*f₃
    let G₂ := 3*F₂+3*r*F₃+r^2*F₄/2-4*r^2*F₂
    let H₀ := r^2*F₂ + r^3*(5*F₃/6) + r^4*(F₄/8-2*F₂)
    F₄=2*p^2*(16*r^2+11)/r^2 ∧ G₂=p^2*(8*r^2-1) ∧ H₀= -p^2*r^2/4 := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> field_simp [hr] <;> ring_nf <;> field_simp [hr] <;> ring

-- At order d^{-2}, α²=-r² and β=-r have been substituted.
theorem third_displacement (r p α : ℂ) (hr : r ≠ 0) (ha : α ≠ 0) :
    let γ := r^2*(16*r^2+11)/(12*α)
    2*p^2*(α*γ+r^2/2) + (-6*p^2/r)*(-r^2)*(-r)/2 +
      (2*p^2*(16*r^2+11)/r^2)*r^4/24 + r*p^2*(-r) +
      (p^2*(8*r^2-1))*(-r^2)/2 - p^2*r^2/4 = 0 := by
  dsimp only
  field_simp [hr,ha]
  ring_nf
  field_simp [hr,ha]
  ring
end BesselShift99
