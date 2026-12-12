import Bridge157Trace
open Finset Mirror150 Bridge155 Tile148 Pauli149 Corner155 Real
open scoped BigOperators Matrix
noncomputable section
namespace Bridge157
variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ} {F : Finset (I×I)} {n : ℕ}
local notation "U" => Config I

def rescale (t : ℝ) (F : Finset (I×I)) (n : ℕ) : Sq (Line U (n+1)) :=
  Matrix.diagonal fun u => (sqrt (quarter t F (u 0)))⁻¹

def B (t : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) : Sq (Line U (n+1)) :=
  sqrt (quarter t F c) • (A t F c n * rescale t F n)

theorem rescale_blocks (h : Ready t F) (n : ℕ) :
    rescale t F n * blocks (fun c => Q t F c n) * rescale t F n =
      blocks (fun c => S t F c n) := by
  ext u v
  simp only [rescale,Matrix.mul_diagonal,Matrix.diagonal_mul,blocks,Q,Matrix.smul_apply,
    smul_eq_mul]
  split
  · rename_i e
    rw [e]
    have qp : 0 < quarter t F (v 0) := sqrt_pos.mpr (sqrt_pos.mpr (h.d _))
    field_simp
  · simp

theorem grow_Q (h : Ready t F) (c : U) (n : ℕ) :
    Q t F c (n+1) = B t F c n * blocks (fun a => Q t F a n) * (B t F c n)ᵀ := by
  have e : (rescale t F n)ᵀ = rescale t F n := Matrix.diagonal_transpose _
  rw [B,Matrix.transpose_smul,Matrix.transpose_mul,e,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,←sq,sq_sqrt (show 0 ≤ quarter t F c from sqrt_nonneg _),
    Q,grow_S h,←rescale_blocks h n]
  simp only [mul_assoc]

theorem partition (K : ℝ) (F : Finset (I×I)) (n : ℕ) :
    (∑ p : Bridge156.Field U n, Bridge156.lattice (Bridge156.within K F) (Bridge156.across K) p) =
      Bridge156.factor K F n * ∑ c,Matrix.trace ((Q (tanh K) F c n)^4) := by
  simp only [Bridge156.partition,Q_mass (thermal K F)]

theorem spectral_partition (K : ℝ) {R : U → Sq (Line U n)} {ev : U → Line U n → ℝ}
    (s : Spectral (tanh K) F R ev) :
    (∑ p : Bridge156.Field U n, Bridge156.lattice (Bridge156.within K F) (Bridge156.across K) p) =
      Bridge156.factor K F n * ∑ c, plane (tanh K) F c * ∑ i,(ev c i)^4 := by
  simp only [Bridge156.partition,s.mass (thermal K F)]

#print axioms grow_Q
#print axioms partition
#print axioms spectral_partition
end Bridge157
