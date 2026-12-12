import OrbitProject149

/-! Connected two-point functions of arbitrary spin products by positive paths.
    Here M is the physical transfer divided by its top eigenvalue. -/
open Finset Pauli149 Tile148
open scoped BigOperators Matrix
noncomputable section
namespace OrbitInsert149
variable {I : Type*} [Fintype I] [DecidableEq I]
def projector (v : Config I → ℝ) : Mat I := Matrix.of fun x y => v x * v y
def cov (M X : Mat I) (a b : List I) (d : ℕ) : ℝ :=
  Matrix.trace (diagonalMark b * M^d * diagonalMark a * X) -
    Matrix.trace (diagonalMark a * X) * Matrix.trace (diagonalMark b * X)

def connectedSum (L : K2 I) (X : Mat I) (a b : List I) (d : ℕ) : ℝ :=
  ∑ x, amplitude X x / size I *
    ((if phase a x.2 = -1 then (2:ℝ) else 0) *
      ∑ y, (L^d) (mark a x) y * amplitude X (mark b y))

theorem rank_slide (v : Config I → ℝ) (A : Mat I) :
    projector v * A * projector v = Matrix.trace (A * projector v) • projector v := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.trace,Matrix.diag,projector, Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem unit_proj (v : Config I → ℝ) (hv : ∑ i, v i * v i = 1) :
    projector v * projector v = projector v := by
  have h := rank_slide v 1
  have k : Matrix.trace (projector v) = 1 := hv
  simpa [k] using h

theorem fixed_power (M X : Mat I) (mx : M*X=X) (n : ℕ) : M^n * X=X := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_assoc,mx,ih]

theorem truncate (M : Mat I) (v : Config I → ℝ) (hv : ∑ i, v i * v i = 1)
    (mx : M * projector v = projector v)
    (a b : List I) (d : ℕ) :
    cov M (projector v) a b d =
    Matrix.trace (diagonalMark b * (M^d *
      (diagonalMark a * projector v - projector v * diagonalMark a) * M^d) * projector v) := by
  have k := fixed_power M _ mx d
  have g : M^d * (projector v * (diagonalMark a * projector v)) =
      Matrix.trace (diagonalMark a * projector v) • projector v := by
    rw [←mul_assoc (projector v),rank_slide,Matrix.mul_smul,k]
  simp only [cov,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,mul_assoc,k,unit_proj v hv,g,
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

theorem tail_state {M : Mat I} {L : K2 I} (h : Mirror149.acts M M L)
    (X : Mat I) (b : List I) (d : ℕ) (u : Label I) :
    Matrix.trace (diagonalMark b * (M^d * Z u * M^d) * X) =
      ∑ y, (L^d) u y * amplitude X (mark b y) := by
  have k : M^d * Z u * M^d = ∑ y, (L^d) u y • Z y := Mirror149.powers h d _
  rw [k]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,mark_action,amplitude]

theorem positive_cov {M : Mat I} {L : K2 I} (h : Mirror149.acts M M L)
    (v : Config I → ℝ) (hv : ∑ i, v i * v i = 1)
    (mx : M * projector v = projector v)
    (xp : PositiveExpansion (projector v))
    (a b : List I) (d : ℕ) :
    cov M (projector v) a b d = connectedSum L (projector v) a b d := by
  have sc : diagonalMark a * projector v - projector v * diagonalMark a =
       ∑ x, (amplitude (projector v) x / size I) •
        ((if phase a x.2 = -1 then (2:ℝ) else 0) • Z (mark a x)) := by
    conv => lhs; rw [xp.2, Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
    simp only [Matrix.mul_smul,Matrix.smul_mul,←smul_sub,commutator]
  rw [truncate M v hv mx,sc]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,tail_state h,connectedSum]

theorem sum_nonnegative (L : K2 I) (nn : ∀ m : ℕ, ∀ x y, 0 ≤ (L^m) x y)
    (X : Mat I) (xp : PositiveExpansion X) (a b : List I) (d : ℕ) :
    0 ≤ connectedSum L X a b d := by
  apply sum_nonneg
  intro x _
  refine mul_nonneg (div_nonneg (xp.1 _) size_pos.le) (mul_nonneg ?_ ?_)
  · split <;> norm_num
  · exact sum_nonneg fun y _ => mul_nonneg (nn _ _ _) (xp.1 _)

theorem ising_cov (t q s : ℝ) (ht : 0≤t) (lt : t≤1) (hq : 1≤q)
    (E : Finset (I × I)) (v : Config I → ℝ) (hv : ∑ i, v i * v i = 1)
    (mx : (s • Mirror149.normT t q E) * projector v = projector v)
    (lim : EvenLimit (s • Mirror149.normT t q E) (projector v))
    (a b : List I) (d : ℕ) :
    cov (s • Mirror149.normT t q E) (projector v) a b d =
      connectedSum ((s*s) • Mirror149.P t q E) (projector v) a b d ∧
    0 ≤ cov (s • Mirror149.normT t q E) (projector v) a b d := by
  have xp := physical_expansion t q s ht lt hq E _ lim
  have p := Mirror149.scale_acts (Mirror149.normalized t q (by linarith) E) s s
  have eq := positive_cov p v hv mx xp a b d
  refine ⟨eq,eq.symm ▸ sum_nonnegative _ ?_ _ xp a b d⟩
  intro m x y
  rw [smul_pow,Matrix.smul_apply,smul_eq_mul]
  exact mul_nonneg (pow_nonneg (mul_self_nonneg s) _)
    ((Mirror149.all_steps (Mirror149.process t q ht lt hq E) m).1 _ _)

#print axioms rank_slide
#print axioms truncate
#print axioms positive_cov
#print axioms ising_cov
end OrbitInsert149
