import Distance85

namespace Project86

def diff {R : Type*} [Ring R] (f : ℕ → R) : ℕ → ℕ → R
  | 0, d => f d
  | k+1, d => diff f k (d+1) - diff f k d

theorem power_difference {R : Type*} [Ring R] (B : R) (k d : ℕ) :
    diff (fun j => B^j) k d = B^d*(B-1)^k := by
  induction k generalizing d with
  | zero => simp [diff]
  | succ k ih =>
    simp only [diff, ih, pow_succ B d, ← sub_mul]
    rw [show B^d*B-B^d=B^d*(B-1) by rw [mul_sub,mul_one], mul_assoc, ← pow_succ']

-- t is a central scalar in the application; no commutativity of matrices
-- or diagonalizability of the physical odd transfer is assumed.
theorem delayed_difference {R : Type*} [Ring R] (B t C : R) (k d : ℕ)
    (defect : B*(B-1)=t*C) (central : Commute t C) :
    diff (fun j => B^j) k (d+k) = B^d*(t^k*C^k) := by
  have comm : Commute B (B-1) := (Commute.refl B).sub_right (Commute.one_right B)
  rw [power_difference,pow_add,mul_assoc, ← comm.mul_pow,defect,central.mul_pow]

-- A sequence with vanishing mth difference is fixed by the first m values.
theorem propagate_zero {R : Type*} [Ring R] (f : ℕ → R) (m : ℕ)
    (seed : ∀ j < m, f j=0) (top : ∀ d, diff f m d=0) : ∀ d, f d=0 := by
  induction m generalizing f with
  | zero => exact top
  | succ m ih =>
    have shift : ∀ k d, diff (fun j => f (j+1)-f j) k d = diff f (k+1) d := by
      intro k
      induction k with
      | zero => intro d; rfl
      | succ k hk => intro d; simp only [diff, hk]
    have flat := ih (fun j => f (j+1)-f j)
      (by intro j hj; change f (j+1)-f j=0; rw [seed (j+1) (by omega),seed j (by omega),sub_self])
      (by intro d; rw [shift,top])
    intro d
    induction d with
    | zero => exact seed 0 (by omega)
    | succ d hd => exact (sub_eq_zero.mp (flat d)).trans hd

-- First coefficient of B(B-1) at an idempotent P. On its image this
-- is exactly the transverse one-particle walk, even for nonsymmetric B.
theorem projected_defect {R : Type*} [Ring R] (P A : R) (h : P*P=P) :
    P*(P*A+A*P-A)=(P*A*P) ∧ (P*A+A*P-A)*P=(P*A*P) := by
  constructor
  · simp only [mul_sub,mul_add,← mul_assoc,h,add_sub_cancel_left]
  · simp only [sub_mul,add_mul,mul_assoc,h,add_sub_cancel_right]

end Project86
