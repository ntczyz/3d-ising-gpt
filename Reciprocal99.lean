import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace Reciprocal99

-- Removing the scalar from the inverse transverse transfer leaves the
-- opposite-signed transverse factors. Order matters in this identity.
theorem reverse_step {G : Type*} [Group G] (D B : G) :
    B * (D*B)⁻¹ * B⁻¹ = D⁻¹ * B⁻¹ := by simp [mul_assoc]

theorem conjugate_steps {G : Type*} [Group G] (S T : G) (k : Nat) :
    (S*T*S⁻¹)^k = S*T^k*S⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih,pow_succ]; simp [mul_assoc]

-- Two local bond factors with opposite signs. The indeterminate and the
-- involution commute, as is the case for a scalar and a Walsh flip.
theorem bond_inverse {R : Type*} [Ring R] (A : R) :
    (1+A)*(1-A) = 1-A*A := by simp [mul_sub, add_mul]; abel

theorem cayley_flip {F : Type*} [Field F] (s : F) (hs : s≠0) (h : 1-s≠0) :
    (1+s⁻¹)/(1-s⁻¹) = -((1+s)/(1-s)) := by
  have h' : 1-s⁻¹ ≠ 0 := by
    intro eq
    have e : s⁻¹ = 1 := (sub_eq_zero.mp eq).symm
    have es : s=1 := by simpa using congrArg Inv.inv e
    exact h (by rw [es, sub_self])
  rw [←neg_div, div_eq_div_iff h' h]
  field_simp [hs]
  ring

end Reciprocal99
