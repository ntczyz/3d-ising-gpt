import Bridge157Omega
open Finset Mirror150 Bridge155 Tile148 Pauli149 Corner155 Corner156 Real
open scoped BigOperators Matrix
noncomputable section
namespace Bridge157
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem trace_swap (A B : Sq X) (k : ℕ) :
    Matrix.trace ((A*B)^k) = Matrix.trace ((B*A)^k) := by
  have e : ∀ j : ℕ, (A*B)^j * A = A * (B*A)^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,ih,pow_succ']
      simp only [mul_assoc]
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ,←mul_assoc,e,Matrix.trace_mul_comm (A * (B*A)^k) B,pow_succ',mul_assoc]

theorem trace_rot (R M : Sq X) (o : R*Rᵀ=1) (k : ℕ) :
    Matrix.trace ((rot R M)^k) = Matrix.trace (M^k) := by
  rw [rot,mul_assoc,trace_swap Rᵀ, mul_assoc,o,mul_one]

variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ} {F : Finset (I×I)} {n : ℕ}
local notation "U" => Config I

theorem S_symm (t : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) : (S t F c n)ᵀ=S t F c n := by
  unfold S L
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,square_symm,mul_assoc]

theorem dressed_LL (h : Ready t F) (c : U) (n : ℕ) :
    dressed t F c n = L t F c n * (L t F c n * square (plane t F) (V t) n) := by
  ext u v
  simp only [L,Matrix.diagonal_mul,Corner156.dressed,←mul_assoc,←sq,sq_sqrt (h.w c u).le]

theorem S_trace (h : Ready t F) (c : U) (n k : ℕ) :
    Matrix.trace ((dressed t F c n)^k)=Matrix.trace ((S t F c n)^k) := by
  rw [dressed_LL h,trace_swap,S]

theorem quarter_pow (h : Ready t F) (c : U) : quarter t F c ^ 4=plane t F c := by
  rw [show 4=2*2 from rfl,pow_mul,quarter,sq_sqrt (sqrt_nonneg _),sq_sqrt (h.d _).le]

theorem Q_mass (h : Ready t F) (c : U) (n : ℕ) :
    Matrix.trace ((Q t F c n)^4)=Bridge156.mass t F n c := by
  rw [Q,smul_pow,Matrix.trace_smul,quarter_pow h,smul_eq_mul,Bridge156.mass,S_trace h]

theorem Spectral.mass {R : U → Sq (Line U n)} {ev : U → Line U n → ℝ}
    (s : Spectral t F R ev) (h : Ready t F) (c : U) :
    Bridge156.mass t F n c = plane t F c * ∑ i,(ev c i)^4 := by
  rw [Bridge156.mass,S_trace h,←trace_rot _ _ (s.1 c),s.2,Matrix.diagonal_pow]
  simp [Matrix.trace]

#print axioms S_trace
#print axioms Q_mass
#print axioms Spectral.mass
end Bridge157
