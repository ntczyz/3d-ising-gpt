import Perron172Delete
open Gate165 Modes171 Perron172 Finset Classical
open scoped BigOperators
noncomputable section
namespace Ratio173
variable {I E : Type} [Fintype I] [LinearOrder I] [Fintype E] [DecidableEq E]
variable (l r : E → I)

theorem coeff_le (t : ℝ) (p : 0<t) (u : t<1) (s q : State E) :
    coeff t s * coeff t q ≤ coeff t (xorState s q) := by
  rw [coeff,coeff,coeff,←prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    split_ifs <;> positivity
  · intro i _
    simp only [xorState]
    rcases Bool.eq_false_or_eq_true (s i) with a|a <;>
      rcases Bool.eq_false_or_eq_true (q i) with b|b <;> simp [a,b]
    nlinarith

theorem shift_char (k : State I) (s : State E)
    (w : ∀ x,expansion l r s x=chi x k) (j : State I) (q : State E) (x : State I) :
    chi x (xorState k j)*expansion l r (xorState s q) x =
      chi x j*expansion l r q x := by
  have m : expansion l r (xorState s q) x=expansion l r s x*expansion l r q x := by
    simp only [expansion,xorState,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rcases Bool.eq_false_or_eq_true (s i) with a|a <;>
      rcases Bool.eq_false_or_eq_true (q i) with b|b <;> simp [a,b,←sq,mul_pow,spin_sq]
  rw [m,w,chi_sym x (xorState k j),mul_chi,chi_sym k x,chi_sym j x,mul_mul_mul_comm]
  rw [show chi x k*chi x k=1 from sign_sq (occupied k) x,one_mul]

theorem compare (t : ℝ) (p : 0<t) (u : t<1) (k : State I) (s : State E)
    (w : ∀ x,expansion l r s x=chi x k) (j : State I) :
    coeff t s * walsh (horizontal l r t) j ≤ walsh (horizontal l r t) (xorState k j) := by
  rw [characters,characters,mul_sum]
  conv_rhs => rw [←Equiv.sum_comp (Equiv.ofBijective _ (shift s).bijective)]
  apply sum_le_sum
  intro q _
  change _ ≤ coeff t (xorState s q) * ∑ x,chi x (xorState k j)*expansion l r (xorState s q) x
  simp only [shift_char l r k s w,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (coeff_le t p u s q) (signs l r t p j q).2

theorem row (t K : ℝ) (p : 0<t) (u : t<1) (g : 0<K) (k : State I) (s : State E)
    (w : ∀ x,expansion l r s x=chi x k) (i j : State I) :
    coeff t s * fourier (horizontal l r t) (energyT K) i j ≤
      fourier (horizontal l r t) (energyT K) (xorState k i) j := by
  rw [fourier,fourier,mul_sum]
  apply sum_le_sum
  intro z _
  have m : xorState (xorState k i) z=xorState k (xorState i z) := by
    funext a
    simp only [xorState]
    cases k a <;> cases i a <;> cases z a <;> rfl
  rw [m,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (compare l r t p u k s w _) (plus K g z).le) (all_nn l r t p _)

#print axioms coeff_le
#print axioms shift_char
#print axioms compare
#print axioms row
end Ratio173
