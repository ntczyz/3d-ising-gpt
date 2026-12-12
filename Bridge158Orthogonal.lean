import Bridge158Eigen
open Finset Flip158 Bridge155 Mirror150 Tile148
open scoped BigOperators Matrix
noncomputable section
namespace Bridge158
variable {n : ℕ}

def pair : Bool × Bool ≃ U where
  toFun := fun p i => if i then p.2 else p.1
  invFun := fun x => (x false,x true)
  left_inv := by rintro ⟨x,y⟩; rfl
  right_inv := by intro x; funext i; cases i <;> rfl

set_option maxHeartbeats 900000 in
theorem atom_orthogonal {t : ℝ} (ht : t^2=1) (d e : U) :
    (∑ a,atom t d a * atom t e a) = if d=e then 2 else 0 := by
  obtain ⟨⟨d₁,d₂⟩,rfl⟩ := pair.surjective d
  obtain ⟨⟨e₁,e₂⟩,rfl⟩ := pair.surjective e
  rw [←Equiv.sum_comp pair,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,pair.injective.eq_iff]
  have alt : t=1 ∨ t= -1 := by
    have : (t-1)*(t+1)=0 := by linarith
    rcases mul_eq_zero.mp this with h|h
    · left; linarith
    · right; linarith
  rcases alt with rfl|rfl <;> cases d₁ <;> cases d₂ <;> cases e₁ <;> cases e₂ <;>
    norm_num [atom,phase,A,spin,pair]

theorem bell_orthogonal (w v : L n) :
    (∑ x,bell w x * bell v x) = if w=v then 2^n else 0 := by
  induction n with
  | zero => simp [bell_zero,Subsingleton.elim w v]
  | succ n ih =>
    rw [←Fin.cons_self_tail w,←Fin.cons_self_tail v,line_sum]
    generalize w 0 = d
    generalize v 0 = e
    generalize Fin.tail w = y
    generalize Fin.tail v = z
    have k (a : U) (x : L n) :
        bell (Fin.cons d y) (Fin.cons a x) * bell (Fin.cons e z) (Fin.cons a x) =
        atom (parity y) d a * atom (parity z) e a * (bell y x * bell z x) := by
      rw [bell_cons,bell_cons,mul_mul_mul_comm]
    simp only [k,←mul_sum,ih,←sum_mul]
    by_cases h : y=z
    · subst z
      rw [atom_orthogonal (Bridge158.parity_sq _)]
      by_cases e : d=e <;> simp [e,pow_succ']
    · simp [h]

theorem orthogonal (n : ℕ) :
    (basis n)ᵀ * basis n = (2:ℝ)^n • (1 : Sq (L n)) := by
  ext w v
  simp [Matrix.mul_apply,Matrix.one_apply,basis,bell_orthogonal]

theorem inverse (n : ℕ) : ((2:ℝ)^n)⁻¹ • (basis n)ᵀ * basis n=1 := by
  rw [Matrix.smul_mul,orthogonal,inv_smul_smul₀ (by positivity : (2:ℝ)^n ≠ 0)]

theorem diagonalized (b : ℝ) (n : ℕ) :
    (((2:ℝ)^n)⁻¹ • (basis n)ᵀ) * Q b n * basis n = Matrix.diagonal (fun w => eigen b w) := by
  rw [mul_assoc,Q_diagonal,←mul_assoc,inverse,one_mul]

#print axioms atom_orthogonal
#print axioms orthogonal
#print axioms diagonalized
end Bridge158
