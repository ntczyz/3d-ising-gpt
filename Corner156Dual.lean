import Corner156Det
import Mathlib.LinearAlgebra.Matrix.Trace
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Corner156
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "U" => Config I
local notation "R" => Line (Config I) n

def companion (b : U) (A : Sq R) : Sq R :=
  Matrix.diagonal sign * (twist (opp b) A)ᵀ * Matrix.diagonal sign

def massMatrix (t : ℝ) (F : Finset (I×I)) (c : U) (m : ℕ) :=
  plane t F c • (dressed t F c m)^4

def factor (t : ℝ) (F : Finset (I×I)) (m : ℕ) :=
  dPair t F * scale t F m^4

theorem sign_square (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    let S : Sq (Line (Config I) n) := Matrix.diagonal sign
    S * S = 1 := by
  dsimp only
  rw [Matrix.diagonal_mul_diagonal]
  ext x y
  rw [Matrix.diagonal_apply,Matrix.one_apply,sign_unit]

theorem companion_mul (b : U) (A B : Sq R) :
    companion b (A*B) = companion b B * companion b A := by
  unfold companion
  rw [twist_mul,Matrix.transpose_mul]
  let S : Sq R := Matrix.diagonal sign
  let C := (twist (opp b) A)ᵀ
  let D := (twist (opp b) B)ᵀ
  change S*(D*C)*S=S*D*S*(S*C*S)
  have p : S*S=1 := sign_square _ _
  rw [←mul_assoc (S*D*S),←mul_assoc (S*D*S),mul_assoc (S*D) S S,p,mul_one,mul_assoc S D C]

theorem companion_trace (b : U) (A : Sq R) :
    Matrix.trace (companion b A)=Matrix.trace A := by
  unfold companion
  rw [Matrix.trace_mul_comm,←mul_assoc,sign_square,one_mul,Matrix.trace_transpose]
  exact Equiv.sum_comp (Equiv.ofBijective _ (alt_sq (n:=n) (opp b)).bijective)
    (fun u => A u u)

theorem inverse_step (t : ℝ) (F : Finset (I×I)) (b : U) (hb : ∀ e∈F,b e.1≠b e.2)
    (c : U) (n : ℕ) :
    dressed t F c n * companion b (dressed t F (Tile148.flip b c) n) =
      scale t F n • (1 : Sq (Line U n)) := by
  rw [companion,←mul_assoc,←mul_assoc,cross t F b hb,Matrix.smul_mul,sign_square]

theorem fourth {X : Type*} [Fintype X] [DecidableEq X] {A B : Sq X} {s : ℝ}
    (h : A*B=s • (1 : Sq X)) : A^4*B^4=s^4 • (1 : Sq X) := by
  have x : ∀ k : ℕ,A^k*B^k=s^k • (1 : Sq X) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ A,pow_succ' B,mul_assoc,←mul_assoc A B,h,Matrix.smul_mul,one_mul,
        Matrix.mul_smul,ih,smul_smul,pow_succ']
  exact x 4

theorem mass_cross (t : ℝ) (F : Finset (I×I)) (b : U) (hb : ∀ e∈F,b e.1≠b e.2)
    (c : U) (n : ℕ) :
    massMatrix t F c n * companion b (massMatrix t F (Tile148.flip b c) n) =
      factor t F n • (1 : Sq (Line U n)) := by
  let B := dressed t F (Tile148.flip b c) n
  have a (d : ℝ) : companion b (d • B^4)=d • companion b B ^ 4 := by
    have h : twist (opp b) (d • B^4)=d • twist (opp b) (B^4) := by
      ext x y
      simp only [twist,Matrix.smul_apply]
    have f : companion b (B^4)=companion b B ^ 4 := by
      simp only [show (4:ℕ)=2+2 from rfl,pow_add,sq,companion_mul]
    rw [companion,h,Matrix.transpose_smul,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (d • ·) f
  unfold massMatrix
  rw [a,Matrix.smul_mul,Matrix.mul_smul,fourth (inverse_step t F b hb c n),smul_smul,
    smul_smul,plane_pair t F b hb]
  rfl

#print axioms companion_mul
#print axioms companion_trace
#print axioms inverse_step
#print axioms mass_cross
end Corner156
