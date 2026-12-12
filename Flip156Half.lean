import Flip156Obstruction
import Mathlib.Data.Real.Sqrt
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156
open scoped Matrix BigOperators
noncomputable section
namespace Flip156
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "U" => Config I

def half (t : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) : Sq (Line U n) :=
  Matrix.diagonal (fun x => Real.sqrt (weight t F c n x))

def symmetric (t : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) : Sq (Line U n) :=
  half t F c n * square (plane t F) (V t) n * half t F c n

theorem weight_pos {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I × I))
    (c : U) (n : ℕ) (x : Line U n) : 0 < weight t F c n x := by
  have edgepos (a b : Bool) : 0<edge t a b := by
    cases a <;> cases b <;> simp [edge,spin] <;> linarith
  have p (a b : U) : 0<V t a b :=
    prod_pos (fun i _ => edgepos (a i) (b i))
  have q (a : U) : 0<plane t F a := by
    apply prod_pos
    intro e _
    have w := edgepos (a e.1) (a e.2)
    unfold edge at w
    rw [pair,←mul_assoc]
    linarith
  unfold weight wire
  exact prod_pos (fun i _ => mul_pos (q (x i)) (p (before c x i) (x i)))

theorem half_det {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I × I))
    (c : U) (n : ℕ) : (half t F c n).det ≠ 0 := by
  rw [half,Matrix.det_diagonal]
  exact (prod_pos (fun i _ => Real.sqrt_pos.mpr (weight_pos ht lt F c n i))).ne'

theorem half_cross {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I × I))
    (c : U) (n : ℕ) :
    dressed t F c n * half t F c n = half t F c n * symmetric t F c n := by
  have p : half t F c n * half t F c n = Matrix.diagonal (weight t F c n) := by
    rw [half,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    exact Real.mul_self_sqrt (weight_pos ht lt F c n i).le
  rw [as_product,←p,symmetric]
  simp only [mul_assoc]

theorem half_trace {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I × I))
    (c : U) (n k : ℕ) :
    Matrix.trace (dressed t F c n ^ k)=Matrix.trace (symmetric t F c n ^ k) := by
  have u := isUnit_iff_ne_zero.mpr (half_det ht lt F c n)
  have p : dressed t F c n ^ k * half t F c n = half t F c n * symmetric t F c n ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,mul_assoc,half_cross ht lt,←mul_assoc,ih,mul_assoc,pow_succ]
  have h := congrArg (fun Q : Sq (Line U n) => (Q*(half t F c n)⁻¹).trace) p
  dsimp only at h
  rwa [mul_assoc,Matrix.mul_nonsing_inv _ u,mul_one,Matrix.trace_mul_comm (half _ _ _ _*_),
    ←mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul] at h

theorem no_half_reciprocal {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I × I))
    (ne : F.Nonempty) (b : U) (hb : ∀ e∈F,b e.1≠b e.2) (n : ℕ) :
    ¬ Reciprocal (symmetric t F plus (n+1)) := by
  rintro ⟨P,v,τ,r,m,hr,h⟩
  apply no_reciprocal ht lt F ne b hb n
  refine ⟨half t F plus (n+1)*P,v,τ,r,⟨?_,?_⟩,hr,h⟩
  · rw [Matrix.det_mul]
    exact mul_ne_zero (half_det ht lt _ _ _) m.basis
  · rw [←mul_assoc,half_cross ht lt,mul_assoc,m.eigen,mul_assoc]

theorem no_half_independent {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I × I))
    (ne : F.Nonempty) (b : U) (hb : ∀ e∈F,b e.1≠b e.2) (n : ℕ) :
    ¬ Independent (symmetric t F plus (n+1)) J :=
  fun h => no_half_reciprocal ht lt F ne b hb n (independent_reciprocal h)

#print axioms half_trace
#print axioms no_half_independent
end Flip156
