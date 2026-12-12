import Vacuum166
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
open Gate165 Vacuum166 Real
noncomputable section
namespace Sheet168

def alpha (K : ℝ) := M (tanh K)/P (tanh K)
def beta (K : ℝ) := B (tanh K)^4/P (tanh K)^2

theorem c4 (K : ℝ) : P (tanh K) * (cosh K)^4 = cosh (4*K) := by
  rw [P,tanh_eq_sinh_div_cosh,show 4*K=(K+K)+(K+K) by ring,cosh_add,
    cosh_add,sinh_add]
  field_simp
  ring

theorem s4 (K : ℝ) : M (tanh K) * (cosh K)^4 = sinh (4*K) := by
  rw [M,tanh_eq_sinh_div_cosh,show 4*K=(K+K)+(K+K) by ring,sinh_add,
    cosh_add,sinh_add]
  field_simp
  ring

theorem b2 (K : ℝ) : B (tanh K) * (cosh K)^2 = 1 := by
  rw [B,tanh_eq_sinh_div_cosh,div_pow,sub_mul,one_mul,
    div_mul_cancel₀ _ (pow_ne_zero _ (cosh_pos K).ne'),cosh_sq_sub_sinh_sq]

theorem alpha_eq (K : ℝ) : alpha K = tanh (4*K) := by
  rw [alpha,tanh_eq_sinh_div_cosh (4*K),←s4,←c4,
    mul_div_mul_right _ _ (pow_ne_zero _ (cosh_pos K).ne')]

theorem beta_eq (K : ℝ) : beta K = 1 / (cosh (4*K))^2 := by
  rw [beta,←c4,mul_pow,←pow_mul]
  have h := pow_ne_zero 8 (cosh_pos K).ne'
  have a : B (tanh K)^4 * (cosh K)^8 = 1 := by
    rw [show (8:ℕ)=2*4 by decide,pow_mul,←mul_pow,b2,one_pow]
  rw [←a]
  exact (mul_div_mul_right _ _ h).symm

theorem field (K : ℝ) (e : Bool) :
    (1+alpha K * spin e) * cosh (4*K) = exp (4*K*spin e) := by
  rw [alpha_eq,tanh_eq_sinh_div_cosh,add_mul,one_mul,
    mul_right_comm _ (spin e),div_mul_cancel₀ _ (cosh_pos _).ne']
  cases e <;> simp [spin,cosh_eq,sinh_eq] <;> ring

theorem plaquette (K : ℝ) (p : Bool) :
    (if p then beta K else 1) * cosh (4*K) = exp (log (cosh (4*K)) * spin p) := by
  have c := cosh_pos (4*K)
  cases p
  · simp [spin,exp_log c]
  · simp [spin,beta_eq,exp_neg,exp_log c]
    field_simp
    ring

theorem cell (K : ℝ) (e p : Bool) :
    (1+alpha K * spin e) * (if p then beta K else 1) * cosh (4*K)^2 =
      exp (4*K*spin e + log (cosh (4*K))*spin p) := by
  rw [exp_add,←field,←plaquette]
  ring

#print axioms alpha_eq
#print axioms beta_eq
#print axioms cell
end Sheet168

