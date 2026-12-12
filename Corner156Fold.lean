import Corner156Dual
open Finset Tile148 Pauli149 Mirror150 Bridge155 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Corner156
variable {X I : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
variable {n : ℕ} {A B : Sq X} {s : ℝ}
local notation "U" => Config I
local notation "R" => Line (Config I) n

theorem other (hs : s≠0) (e : A * B = s • (1 : Sq X)) :
    B * A = s • (1 : Sq X) := by
  have h : A * (s⁻¹ • B)=1 := by
    rw [Matrix.mul_smul,e,inv_smul_smul₀ hs]
  have k := Matrix.mul_eq_one_comm.mp h
  rw [Matrix.smul_mul] at k
  exact (smul_inv_smul₀ hs (B*A)).symm.trans (congrArg (s • ·) k)

theorem inverse (hs : s≠0) (e : A * B = s • (1 : Sq X)) :
    B = s • A⁻¹ := by
  have h : A * (s⁻¹ • B)=1 := by rw [Matrix.mul_smul,e,inv_smul_smul₀ hs]
  rw [Matrix.inv_eq_right_inv h,smul_inv_smul₀ hs]

def fold (A : Sq X) (s : ℝ) := A + s • A⁻¹

def recur (T : Sq X) (s : ℝ) : ℕ → Sq X
  | 0 => 1 + 1
  | 1 => T
  | k+2 => T * recur T s (k+1) - s • recur T s k

theorem recurrent (hs : s≠0) (e : A*B=s • (1 : Sq X)) (k : ℕ) :
    recur (fold A s) s k = A^k+B^k := by
  have eb := other hs e
  have r : fold A s=A+B := by rw [fold,←inverse hs e]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [recur]
    | 1 => simp [recur,r]
    | j+2 =>
      rw [recur,ih (j+1) (by omega),ih j (by omega),r,add_mul,mul_add,mul_add,
        ←pow_succ',←pow_succ' B (j+1),pow_succ' B j,pow_succ' A j,←mul_assoc A B,
        ←mul_assoc B A,e,eb,Matrix.smul_mul,Matrix.smul_mul,one_mul,one_mul,smul_add]
      abel

theorem companion_one (b : U) : companion b (1 : Sq R)=1 := by
  have h : twist (opp b) (1 : Sq R) = 1 :=
    Matrix.submatrix_one_equiv (Equiv.ofBijective _ (alt_sq (n:=n) (opp b)).bijective)
  rw [companion,h,Matrix.transpose_one,mul_one,sign_square]

theorem companion_pow (b : U) (A : Sq R) (k : ℕ) :
    companion b (A^k)=(companion b A)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,companion_one]
  | succ k ih => rw [pow_succ,companion_mul,ih,pow_succ']

theorem pair_traces {A B : Sq R} (b : U) (hs : s≠0)
    (e : A * companion b B=s • (1 : Sq R)) (k : ℕ) :
    Matrix.trace (recur (fold A s) s k)=Matrix.trace (A^k)+Matrix.trace (B^k) := by
  rw [recurrent hs e,Matrix.trace_add,←companion_pow,companion_trace]

theorem mass_positive {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (n : ℕ) :
    0<factor t F n := by
  exact mul_pos (pow_pos (by nlinarith : 0<1-t^2) _) (pow_pos (positive ht lt F n) _)

#print axioms recurrent
#print axioms pair_traces
#print axioms mass_positive
end Corner156
