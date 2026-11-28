import TetraPort131
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Analysis.Complex.Basic

namespace TetraGauge131
open TetraPort131 Matrix
open scoped Matrix BigOperators Kronecker
noncomputable section
variable {F : Type} [Field F]

-- For the adjacent cut of an even four-leg Pfaffian, the two parity blocks
-- have opposite determinants; reversing conventions permits either sign.
def equalSquares (a b c d e f g h : F) :=
  (a*h-b*g)^2=(c*f-d*e)^2
theorem pfaffian (a b c d e f g h : F) (hpf : a*h=b*g-c*f+d*e) :
    equalSquares a b c d e f g h := by
  have h' : a*h-b*g= -(c*f-d*e) := by linear_combination hpf
  unfold equalSquares
  rw [h']; ring

-- Coefficients of s*exp(omega) on four Grassmann generators.
theorem even_wick (s z12 z13 z14 z23 z24 z34 : F) :
    equalSquares s (s*z34) (s*z24) (s*z23) (s*z14) (s*z13) (s*z12)
      (s*(z12*z34-z13*z24+z14*z23)) := by
  apply pfaffian; ring

-- For v wedge exp(omega), flipping the fourth occupancy makes the tensor even.
theorem odd_wick (v1 v2 v3 v4 z12 z13 z14 z23 z24 z34 : F) :
    equalSquares v4 v3 v2 (v2*z34-v3*z24+v4*z23)
      v1 (v1*z34-v3*z14+v4*z13) (v1*z24-v2*z14+v4*z12)
      (v1*z23-v2*z13+v3*z12) := by
  apply pfaffian; ring

def witness (w : F) := ((1+w^3)^4-(w+w^2)^4)*(w+w^2)^4*
    ((1+w^3)^2-(w+w^2)^2)^2

theorem no_even_core (w : F) (hw : witness w≠0) (L R : Four F)
    (left : L.det≠0) (right : R.det≠0) (a b c d e f g h : F)
    (pf : equalSquares a b c d e f g h) :
    flat (cube w) ≠ L*parityFlat a b c d e f g h*R := by
  intro eqn
  have hz := congrArg Matrix.det eqn
  rw [physical_flat,repeated,Matrix.det_mul,Matrix.det_mul,pf_det] at hz
  have zero := (mul_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right right)).resolve_left left
  have both : a*h-b*g=0 ∧ c*f-d*e=0 := by
    unfold equalSquares at pf
    rcases mul_eq_zero.mp zero with s|t
    · rw [s,zero_pow (by decide : 2≠0)] at pf
      exact ⟨s,pow_eq_zero pf.symm⟩
    · rw [t,zero_pow (by decide : 2≠0)] at pf
      exact ⟨pow_eq_zero pf,t⟩
  have id := congrArg Matrix.adjugate eqn
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,
    pf_adj _ _ _ _ _ _ _ _ (sub_eq_zero.mp both.1) (sub_eq_zero.mp both.2),zero_mul,mul_zero,
    physical_flat] at id
  apply hw
  exact (minor (1+w^3) (w+w^2)).symm.trans (congrArg (fun M : Four F => M 3 3) id)

theorem interval (w : ℝ) (hw : 0<w) (h1 : w<1) : 0<witness w := by
  let A := 1+w^3
  let B := w+w^2
  have b : 0<B := by dsimp [B]; positivity
  have ab : B<A := by
    have : 0<(1+w)*(1-w)^2 := mul_pos (by linarith) (sq_pos_of_pos (by linarith))
    dsimp [A,B]; linarith only [this]
  have s := pow_lt_pow_left ab b.le (by decide : 2≠0)
  have f := pow_lt_pow_left ab b.le (by decide : 4≠0)
  exact mul_pos (mul_pos (sub_pos.mpr f) (pow_pos b 4)) (pow_pos (sub_pos.mpr s) 2)
theorem complex_interval (w : ℝ) (hw : 0<w) (h1 : w<1) : witness (w:ℂ)≠0 := by
  have h := (interval w hw h1).ne'
  unfold witness at *
  exact_mod_cast h

def pairEquiv : Fin 4 ≃ Bool × Bool where
  toFun := pair
  invFun := fun p => if p.1 then (if p.2 then 1 else 3) else (if p.2 then 2 else 0)
  left_inv := by decide
  right_inv := by decide

def pairGauge (A B : Matrix Bool Bool F) : Four F := (A ⊗ₖ B).submatrix pairEquiv pairEquiv
theorem pair_value (A B : Matrix Bool Bool F) (i j : Fin 4) :
    pairGauge A B i j=A (pair i).1 (pair j).1*B (pair i).2 (pair j).2 := rfl
theorem pair_nonzero (A B : Matrix Bool Bool F) (hA : A.det≠0) (hB : B.det≠0) :
    (pairGauge A B).det≠0 := by
  rw [pairGauge,Matrix.det_submatrix_equiv_self,Matrix.det_kronecker]
  exact mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB)

-- The geometric tensor is symmetric under every permutation of its four terminals.
-- An odd parity signature is made even by interchanging 0 and 1 on one leg.
theorem physical_no_gauge (w : ℝ) (hw : 0<w) (h1 : w<1) (π : Equiv.Perm (Fin 4))
    (A B C D : Matrix Bool Bool ℂ) (rA : A.det≠0) (rB : B.det≠0) (rC : C.det≠0) (rD : D.det≠0)
    (a b c d e f g h : ℂ) (pf : equalSquares a b c d e f g h) :
    flat (fun s => cube (w:ℂ) (s ∘ π)) ≠ pairGauge A B * parityFlat a b c d e f g h *
      (pairGauge C D)ᵀ := by
  simp_rw [TetraPort131.order]
  exact no_even_core _ (complex_interval w hw h1) _ _ (pair_nonzero _ _ rA rB)
    (by rw [Matrix.det_transpose]; exact pair_nonzero _ _ rC rD) _ _ _ _ _ _ _ _ pf

end
end TetraGauge131
