import Bridge158
open Finset Flip158 Bridge155 Mirror150 Tile148
open scoped BigOperators Matrix
noncomputable section
namespace Bridge158
variable {n : ℕ}

theorem Q_action (b : ℝ) (f : L (n+1) → ℝ) (a : U) (x : L n) :
    (Q b (n+1) *ᵥ f) (Fin.cons a x) = (b-A a) * f (rev (Fin.cons a x)) +
      ∑ y,Q (A a) n x y * f (Fin.cons a y) := by
  have e (z : L (n+1)) : Q b (n+1) (Fin.cons a x) z =
      (b-A a) * (if rev (Fin.cons a x)=z then 1 else 0) +
      (if a=z 0 then Q (A a) n x (Fin.tail z) else 0) := by simp [Q]
  simp only [Matrix.mulVec,Matrix.dotProduct,e,add_mul,sum_add_distrib]
  congr 1
  · simp [mul_ite,ite_mul]
  · rw [line_sum]
    simp [ite_mul]

theorem atom_value (b : ℝ) (a d : U) (w : L n) (h : atom (parity w) d a ≠ 0) :
    (b-A a) * parity (Fin.cons d w) + eigen (A a) w = eigen b (Fin.cons d w) := by
  have ha : A a = parity w * spin (d false) := by
    by_contra ne
    exact h (if_neg ne)
  have k : A a * parity w = spin (d false) := by
    rw [ha,mul_right_comm,←sq,Bridge158.parity_sq,one_mul]
  have f : spin (d false) * phase d = -spin (d true) := by
    rw [phase,A,mul_neg,←mul_assoc,←sq,Pauli149.spin_sq,one_mul]
  rw [eigen,eigen,amount_cons,parity_cons,k,sub_mul,←mul_assoc (A a),
    mul_right_comm (A a),k,f]
  ring

theorem Q_bell (b : ℝ) (w x : L n) :
    (Q b n *ᵥ bell w) x = eigen b w * bell w x := by
  induction n generalizing b with
  | zero => simp [Matrix.mulVec,Matrix.dotProduct,eigen,parity,amount,Q_zero,bell_zero]
  | succ n ih =>
    rw [←Fin.cons_self_tail w,←Fin.cons_self_tail x]
    generalize w 0 = d
    generalize x 0 = a
    generalize Fin.tail w = z
    generalize Fin.tail x = u
    rw [Q_action,bell_rev,bell_cons]
    simp only [bell_cons,mul_left_comm (Q (A a) n u _ ) (atom (parity z) d a),←mul_sum]
    have e : ∑ y,Q (A a) n u y * bell z y = eigen (A a) z * bell z u := ih (A a) z u
    rw [e]
    by_cases h : atom (parity z) d a = 0
    · simp [h]
    · rw [←atom_value b a d z h]
      ring

def basis (n : ℕ) : Sq (L n) := fun x w => bell w x

theorem Q_diagonal (b : ℝ) (n : ℕ) :
    Q b n * basis n = basis n * Matrix.diagonal (fun w => eigen b w) := by
  ext x w
  rw [Matrix.mul_diagonal,mul_comm]
  exact Q_bell b w x

#print axioms Q_bell
#print axioms Q_diagonal
end Bridge158
