import OrbitDouble149
import Mirror149Survival

/-! Moving a mark through the fold increases the separation from d to
    d+2b. Subtracting the two traces is an unsigned path selection. -/
open scoped BigOperators Matrix
open Finset Tile148 Diagonal148 Pauli149
noncomputable section
namespace OrbitInsert149
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev K2 (I : Type*) := Matrix (Label I) (Label I) ℝ

def corr (M : Mat I) (a b : List I) (p q : ℕ) : ℝ :=
  Matrix.trace (diagonalMark b * M^p * diagonalMark a * M^q)
def select (L : K2 I) (a b : List I) (k d c : ℕ) : ℝ :=
  ∑ x, (L^k) zeroWord x *
    ((if phase a x.2 = -1 then (2:ℝ) else 0) *
      ∑ y, (L^d) (mark a x) y * (L^c) (mark b y) zeroWord)

theorem selected_nonneg {L : K2 I} (h : Mirror149.SubMarkov L)
    (a b : List I) (k d c : ℕ) : 0 ≤ select L a b k d c := by
  apply sum_nonneg
  intro x _
  refine mul_nonneg ((Mirror149.all_steps h _).1 _ _) (mul_nonneg ?_ ?_)
  · split <;> norm_num
  · exact sum_nonneg fun y _ => mul_nonneg ((Mirror149.all_steps h _).1 _ _)
      ((Mirror149.all_steps h _).1 _ _)

theorem close_mark {M : Mat I} {L : K2 I} (h : Mirror149.acts M M L)
    (b : List I) (c : ℕ) (y : Label I) :
    Matrix.trace (M^c * (diagonalMark b * Z y) * M^c) =
      (Fintype.card (Config I) : ℝ) * (L^c) (mark b y) zeroWord := by
  rw [mark_action]
  have e : M^c * Z (mark b y) * M^c = ∑ w, (L^c) (mark b y) w • Z w :=
    Mirror149.powers h c _
  rw [e,Matrix.trace_sum]
  simp [Matrix.trace_smul,trace_word,mul_ite,mul_comm]

def tail (M : Mat I) (b : List I) (d c : ℕ) (X : Mat I) :=
    Matrix.trace (M^c * (diagonalMark b * (M^d * X * M^d)) * M^c)

theorem finish {M : Mat I} {L : K2 I} (h : Mirror149.acts M M L)
    (b : List I) (d c : ℕ) (u : Label I) :
    tail M b d c (Z u) = (Fintype.card (Config I) : ℝ) *
      ∑ y, (L^d) u y * (L^c) (mark b y) zeroWord := by
  have e : M^d * Z u * M^d = ∑ y, (L^d) u y • Z y := Mirror149.powers h d _
  rw [tail,e]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,close_mark h,mul_sum]
  exact sum_congr rfl (fun y _ => mul_left_comm _ _ _)

theorem select_trace {M : Mat I} {L : K2 I} (h : Mirror149.acts M M L)
    (a b : List I) (k d c : ℕ) :
    tail M b d c (diagonalMark a * M^(k+k) - M^(k+k) * diagonalMark a) =
      (Fintype.card (Config I) : ℝ) * select L a b k d c := by
  have init : M^(k+k) = ∑ x, (L^k) zeroWord x • Z x := by
    rw [pow_add]
    have e : M^k * Z zeroWord * M^k = ∑ x, (L^k) zeroWord x • Z x :=
      Mirror149.powers h k _
    simpa only [neutral,mul_one] using e
  rw [init,Matrix.mul_sum,Matrix.sum_mul,←sum_sub_distrib]
  simp only [Matrix.mul_smul,Matrix.smul_mul,←smul_sub,commutator]
  unfold tail select
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro x _
  have e := finish h b d c (mark a x)
  unfold tail at e
  rw [e]
  simp only [←mul_sum]
  ring

theorem cycle (M X : Mat I) (b : List I) (d c : ℕ) :
    tail M b d c X = Matrix.trace (diagonalMark b * M^d * X * M^(d+(c+c))) := by
  unfold tail
  rw [mul_assoc (M^c),Matrix.trace_mul_comm (M^c)]
  simp only [pow_add,mul_assoc]

theorem gap {M : Mat I} {L : K2 I} (h : Mirror149.acts M M L)
    (a b : List I) (k d c : ℕ) :
    corr M a b d ((k+k)+(d+(c+c))) - corr M a b (d+(k+k)) (d+(c+c)) =
      (Fintype.card (Config I) : ℝ) * select L a b k d c := by
  rw [←select_trace h,cycle]
  simp only [corr,pow_add,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,mul_assoc]

theorem monotonicity (t q : ℝ) (ht : 0≤t) (lt : t≤1) (hq : 1≤q)
    (E : Finset (I × I)) (a b : List I) (k d c : ℕ) :
    corr (Mirror149.normT t q E) a b (d+(k+k)) (d+(c+c)) ≤
      corr (Mirror149.normT t q E) a b d ((k+k)+(d+(c+c))) := by
  apply sub_nonneg.mp
  rw [gap (Mirror149.normalized t q (by linarith) E)]
  exact mul_nonneg (Nat.cast_nonneg _) (selected_nonneg (Mirror149.process t q ht lt hq E) _ _ _ _ _)

#print axioms close_mark
#print axioms select_trace
#print axioms gap
#print axioms monotonicity
end OrbitInsert149
