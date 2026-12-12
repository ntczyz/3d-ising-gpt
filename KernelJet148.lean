import BoundaryJet148
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

namespace KernelJet148
open BoundaryJet148
noncomputable section

-- K p n is what remains after dividing off n powers of the argument
-- in the p-th scaled ordinary derivative of the resolvent kernel.
def K (u : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1/(1-u)
  | p+1 => ((n.choose (p+1):ℝ)+u*K u n p)/(1-u)

theorem at_start (u : ℝ) (p : ℕ) : K u 0 p = u^p/(1-u)^(p+1) := by
  induction p with
  | zero => simp [K]
  | succ p ih =>
    rw [K,ih,Nat.choose_eq_zero_of_lt (by omega : 0 < p+1),Nat.cast_zero,zero_add,
        ← mul_div_assoc,div_div,pow_succ' u,pow_succ (1-u) (p+1)]

theorem remainder (u : ℝ) (hu : u≤0) (n p : ℕ) :
    K u n p = n.choose p + u*K u (n+1) p := by
  have h : 0<1-u := by linarith
  induction p with
  | zero => simp only [K,Nat.choose_zero_right,Nat.cast_one]; field_simp
  | succ p ih =>
    conv_rhs => rw [K]
    rw [K,ih,Nat.choose_succ_succ,Nat.cast_add]
    field_simp
    ring

def envelope (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | p+1 => (n.choose (p+1):ℝ) + envelope n p

theorem kernel_bound (u : ℝ) (hu : u≤0) (n p : ℕ) : |K u n p| ≤ envelope n p := by
  have h : 0 < 1-u := by linarith
  induction p with
  | zero =>
    rw [K,envelope,abs_of_pos (by positivity),div_le_iff h]
    linarith
  | succ p ih =>
    rw [K,envelope,abs_div,abs_of_pos h,div_le_iff h]
    refine (abs_add _ _).trans ?_
    rw [abs_mul,abs_of_nonpos hu,abs_of_nonneg (Nat.cast_nonneg _)]
    have ep : 0 ≤ envelope n p := (abs_nonneg _).trans ih
    have np : 0 ≤ (n.choose (p+1):ℝ) := Nat.cast_nonneg _
    have aa := mul_le_mul_of_nonneg_left ih (neg_nonneg.mpr hu)
    linarith only [aa,ep,mul_nonneg (neg_nonneg.mpr hu) np]

def liftOp (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, p => g p
  | r+1, p => p*liftOp g r p + (p+1:ℝ)*liftOp g r (p+1)

theorem mult_choose (n p : ℕ) :
    (p:ℝ)*(n.choose p:ℝ) + (p+1:ℝ)*(n.choose (p+1):ℝ) = n*(n.choose p:ℝ) := by
  have a : ((n:ℝ)+1)*(n.choose p:ℝ) =
      ((n+1).choose (p+1):ℝ)*(p+1:ℝ) := by exact_mod_cast Nat.succ_mul_choose_eq n p
  rw [Nat.choose_succ_succ,Nat.cast_add] at a
  linarith

theorem euler_remainder (u : ℝ) (hu : u≤0) (n r p : ℕ) :
    liftOp (K u n) r p =
      (n:ℝ)^r * (n.choose p:ℝ) + u*liftOp (K u (n+1)) r p := by
  induction r generalizing p with
  | zero => simpa [liftOp] using remainder u hu n p
  | succ r ih =>
    conv_rhs => rw [liftOp]
    rw [liftOp,ih p,ih (p+1),pow_succ]
    linear_combination (n:ℝ)^r * (mult_choose n p)

theorem bound (u : ℝ) (hu : u≤0) (n r p : ℕ) :
    |liftOp (K u n) r p| ≤ liftOp (envelope n) r p := by
  induction r generalizing p with
  | zero => exact kernel_bound u hu n p
  | succ r ih =>
    rw [liftOp,liftOp]
    refine (abs_add _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (show 0<(p:ℝ)+1 by positivity)]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih p) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (ih _) (by positivity))

-- z is the inverse transfer eigenvalue and x k<0.
def tail (n r k : ℕ) (z : ℝ) := z^n * liftOp (K (x k*z) n) r 0

theorem kernel_step (n r k : ℕ) (z : ℝ) (hz : 0≤z) :
    tail n r k z = (n:ℝ)^r*z^n + x k * tail (n+1) r k z := by
  have hx : x k*z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) hz
  rw [tail,tail,euler_remainder _ hx,Nat.choose_zero_right,Nat.cast_one,pow_succ]
  ring

theorem kernel_estimate (n r k : ℕ) (z : ℝ) (hz : 0≤z) :
    |tail n r k z| ≤ liftOp (envelope n) r 0 * z^n := by
  have hx : x k*z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) hz
  rw [tail,abs_mul,abs_of_nonneg (pow_nonneg hz _),mul_comm]
  exact mul_le_mul_of_nonneg_right (bound _ hx n r _) (pow_nonneg hz _)

#print axioms at_start
#print axioms remainder
#print axioms kernel_bound
#print axioms mult_choose
#print axioms euler_remainder
#print axioms kernel_step
#print axioms kernel_estimate
end
end KernelJet148
