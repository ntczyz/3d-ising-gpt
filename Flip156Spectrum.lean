import Corner156Det
open Finset Tile148 Mirror150 Bridge155 Flip155 Corner156
open scoped Matrix BigOperators
noncomputable section
namespace Flip156
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J]
/-- A real diagonalization by a complete family of eigenvectors. -/
structure Modes (A : Sq X) (P : Sq X) (v : X → ℝ) : Prop where
  basis : P.det≠0
  eigen : A*P=P*Matrix.diagonal v

namespace Modes
variable {A B S P : Sq X} {v : X → ℝ} {z : ℝ}

theorem determinant (m : Modes A P v) : A.det=∏ x,v x := by
  have h := congrArg Matrix.det m.eigen
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_comm P.det] at h
  exact mul_right_cancel₀ m.basis h

theorem trace (m : Modes A P v) : A.trace=∑ x,v x := by
  have h := congrArg (fun Q : Sq X => (Q*P⁻¹).trace) m.eigen
  dsimp only at h
  have u : IsUnit P.det := isUnit_iff_ne_zero.mpr m.basis
  rw [mul_assoc,Matrix.mul_nonsing_inv _ u,mul_one,Matrix.trace_mul_comm (P*_),
    ←mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul,Matrix.trace_diagonal] at h
  exact h

theorem fixed_scale [Nonempty X] (m : Modes A P v) (hz : 0<z)
    (det : A.det^2=z^Fintype.card X)
    (τ : Equiv.Perm X) (r : ℝ) (hr : 0≤r) (pair : ∀ x,v x*v (τ x)=r) : r=z := by
  apply (pow_left_inj hr hz.le (show Fintype.card X≠0 from Fintype.card_ne_zero)).mp
  rw [←det,m.determinant,sq]
  calc
    _ = ∏ _ : X,r := by simp
    _ = ∏ x : X,v x*v (τ x) := by simp only [pair]
    _ = _ := by rw [prod_mul_distrib,Equiv.prod_comp]

theorem paired (m : Modes A P v) (hz : 0<z)
    (det : A.det^2=z^Fintype.card X) (sqS : S*S=1) (cross : A*S*B=z • S)
    (τ : Equiv.Perm X) (pair : ∀ x,v x*v (τ x)=z) :
    Modes B (S*P) (fun x => v (τ x)) := by
  have hs : S.det≠0 := by
    have a := congrArg Matrix.det sqS
    rw [Matrix.det_mul,Matrix.det_one] at a
    intro h
    rw [h,zero_mul] at a
    exact zero_ne_one a
  have ha : A.det≠0 := by
    intro h
    rw [h,zero_pow (by decide : 2≠0)] at det
    exact (pow_pos hz _).ne det
  refine ⟨by rw [Matrix.det_mul];exact mul_ne_zero hs m.basis,?_⟩
  let U := A*S
  have hu : IsUnit U.det := by
    rw [isUnit_iff_ne_zero,show U=A*S from rfl,Matrix.det_mul]
    exact mul_ne_zero ha hs
  have e : Matrix.diagonal v * Matrix.diagonal (fun x => v (τ x)) =
      z • (1 : Sq X) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext x y
    simp only [Matrix.diagonal_apply,pair,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
    split <;> simp
  have p : U*(B*(S*P))=U*(S*P*Matrix.diagonal (fun x => v (τ x))) := by
    change A*S*(B*(S*P))=A*S*(S*P*Matrix.diagonal _)
    rw [←mul_assoc,cross,Matrix.smul_mul,←mul_assoc,sqS,one_mul,
      ←mul_assoc,←mul_assoc,mul_assoc A S S,sqS,mul_one,m.eigen,
      mul_assoc,e,Matrix.mul_smul,mul_one]
  have q := congrArg (fun R : Sq X => U⁻¹*R) p
  dsimp only at q
  simpa only [←mul_assoc U⁻¹ U,Matrix.nonsing_inv_mul U hu,one_mul] using q

theorem same_trace [Nonempty X] (m : Modes A P v) (hz : 0<z)
    (det : A.det^2=z^Fintype.card X) (sqS : S*S=1) (cross : A*S*B=z • S)
    (τ : Equiv.Perm X) (r : ℝ) (hr : 0≤r) (pair : ∀ x,v x*v (τ x)=r) :
    B.trace=A.trace := by
  have p := m.fixed_scale hz det τ r hr pair
  subst r
  rw [(m.paired hz det sqS cross τ pair).trace,m.trace,Equiv.sum_comp]
end Modes
#print axioms Modes.fixed_scale
#print axioms Modes.same_trace
end Flip156
