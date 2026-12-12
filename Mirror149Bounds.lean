import Mirror149Max
import Pauli149Event
open scoped BigOperators Matrix
namespace Mirror149
open Finset Tile148 Pauli149
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def volume (I : Type*) [Fintype I] [DecidableEq I] : ℝ := Fintype.card (Config I)
theorem vol_pow : volume I=2^Fintype.card I := by simp [volume,Config,Fintype.card_fun]
theorem vol_pos : 0 < volume I := by rw [vol_pow]; positivity

theorem flipped_args (x y : Config I) : Tile148.flip x y=Tile148.flip y x := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [Tile148.flip,hx,hy]

theorem total_nonneg {f : Config I → ℝ} (h : Walsh I f) :
    0 ≤ ∑ x, f x := by
  induction h with
  | char S =>
    have h (G : Config I) :
        chi S G * (∑ x, chi S x) = ∑ x, chi S x := by
      rw [mul_sum]
      simp_rw [←chi_flip]
      exact flip_sum G _
    by_cases q : ∀ G, 0≤chi S G
    · exact sum_nonneg (fun i _ => q i)
    push_neg at q
    obtain ⟨G,hG⟩ := q
    have t := h G
    by_contra neg
    have hp := mul_pos_of_neg_of_neg hG (lt_of_not_ge neg)
    rw [t] at hp
    exact neg hp.le
  | plus _ _ a b => rw [sum_add_distrib]; exact add_nonneg a b
  | scale hr _ p => rw [←mul_sum]; exact mul_nonneg hr p

theorem symmetric_power (t q : ℝ) (E : Finset (I × I)) (n : ℕ) :
    (normT t q E ^ n)ᵀ=normT t q E ^ n := by
  rw [Matrix.transpose_pow,normT,T, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, V_symm,mul_assoc]

theorem concat (t q : ℝ) (E : Finset (I × I)) (m n : ℕ) :
    (∑ x, boundary t q E (m+n) x)=
    ∑ x, boundary t q E m x * boundary t q E n x := by
  have h (x y : Config I) : (normT t q E ^ m) x y = (normT t q E ^ m) y x :=
    congrArg (fun Z : Mat I => Z y x) (symmetric_power t q E m)
  simp only [boundary,pow_add,act_product]
  simp only [act,mul_one]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_mul]
  exact sum_congr rfl (fun y _ => by rw [h y x])

theorem coef_nonneg (t q : ℝ) (ht : 0≤t) (hq : 1≤q) (E : Finset (I × I))
    (n : ℕ) (S : Finset I) :
    0 ≤ ∑ x, boundary t q E n x * chi S x := by
  have h (x y : Config I) : (normT t q E ^ n) x y = (normT t q E ^ n) y x :=
    congrArg (fun Z : Mat I => Z y x) (symmetric_power t q E n)
  refine le_trans (total_nonneg (cone_power t q ht hq E n (Walsh.char S))) (le_of_eq ?_)
  simp only [boundary,act,mul_one,sum_mul]
  conv_lhs => rw [sum_comm]
  exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by rw [h y x]))

theorem aligned (t q : ℝ) (ht : 0≤t) (hq : 1≤q) (E : Finset (I × I))
    (n : ℕ) (G : Config I) {f : Config I → ℝ} (h : Walsh I f) :
    (∑ x, boundary t q E n x * f (Tile148.flip G x)) ≤
     ∑ x, boundary t q E n x * f x := by
  induction h with
  | char S =>
    have k := mul_le_of_le_one_left (coef_nonneg t q ht hq E n S) (character_le S G)
    simpa only [chi_flip,mul_sum,mul_left_comm (chi S G)] using k
  | plus _ _ a b =>
    simpa only [mul_add,sum_add_distrib] using add_le_add a b
  | @scale f r hr _ a =>
    simpa only [mul_sum,mul_left_comm r] using mul_le_mul_of_nonneg_left a hr

def freeEnd (t q : ℝ) (E : Finset (I × I)) (n : ℕ) :=
   (∑ x, boundary t q E n x)/volume I

theorem lower_product (t q : ℝ) (ht : 0≤t) (hq : 1≤q) (E : Finset (I × I)) (m n : ℕ) :
    freeEnd t q E m * freeEnd t q E n ≤ freeEnd t q E (m+n) := by
  have b : Walsh I (boundary t q E n) := cone_power t q ht hq E n constant
  have h := sum_le_sum (s:=univ) (fun G _ => aligned t q ht hq E m G b)
  have inner (x : Config I) :
      (∑ G, boundary t q E n (Tile148.flip G x)) = ∑ G, boundary t q E n G := by
    refine Eq.trans ?_ (flip_sum x (boundary t q E n))
    exact sum_congr rfl (fun G _ => by rw [flipped_args G x])
  conv_lhs at h =>
    rw [sum_comm]
    simp only [←mul_sum,inner,←sum_mul]
  rw [sum_const,nsmul_eq_mul,card_univ,←concat] at h
  unfold freeEnd
  rw [div_mul_div_comm, div_le_div_iff (mul_pos vol_pos vol_pos) vol_pos,
      ←mul_assoc (∑ x, boundary t q E (m+n) x),mul_comm (∑ x, boundary t q E (m+n) x) (volume I)]
  exact mul_le_mul_of_nonneg_right h vol_pos.le

theorem upper_product (t q : ℝ) (ht : 0≤t) (lt : t≤1) (hq : 1≤q)
    (E : Finset (I × I)) (m n : ℕ) :
    boundary t q E (m+n) plus ≤ boundary t q E m plus * boundary t q E n plus := by
  have b : Walsh I (boundary t q E n) := cone_power t q ht hq E n constant
  rw [boundary, pow_add,act_product]
  conv_rhs =>
    lhs
    rw [boundary,act]
  rw [sum_mul,act]
  apply sum_le_sum
  intro i _
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (max_plus b i) (power_nonneg t q ht lt hq E m plus i)

theorem brackets (t q : ℝ) (ht : 0≤t) (lt : t≤1) (hq : 1≤q) (E : Finset (I × I)) (n : ℕ) :
    freeEnd t q E n ≤ boundary t q E n plus ∧
    boundary t q E n plus ≤ 2^Fintype.card I * freeEnd t q E n := by
  have b : Walsh I (boundary t q E n) := cone_power t q ht hq E n constant
  unfold freeEnd
  constructor
  · rw [div_le_iff vol_pos,mul_comm]
    have h := sum_le_sum (s:=univ) (fun y _ => max_plus b y)
    rw [sum_const,card_univ,nsmul_eq_mul] at h
    exact h
  · rw [←vol_pow,mul_div_cancel₀ _ vol_pos.ne']
    exact single_le_sum (f:=boundary t q E n)
      (fun i _ => boundary_nonneg _ _ ht lt hq E n i) (mem_univ plus)

theorem doubling (t q : ℝ) (E : Finset (I × I)) (n : ℕ) :
    freeEnd t q E (n+n) = freeEnd t q E n ^ 2 +
      (∑ x, (boundary t q E n x - freeEnd t q E n) ^ 2) / volume I := by
  rw [freeEnd,concat]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    ←sum_mul, ←mul_sum, ←pow_two]
  unfold freeEnd volume
  field_simp
  ring

theorem upper_deficit (t q : ℝ) (E : Finset (I × I)) (m n : ℕ) :
    boundary t q E m plus * boundary t q E n plus - boundary t q E (m+n) plus =
     ∑ x, (normT t q E ^ m) plus x * (boundary t q E n plus - boundary t q E n x) := by
  simp only [boundary,pow_add,act_product]
  simp only [act,mul_one,mul_sub,sum_mul,sum_sub_distrib]

#print axioms doubling
#print axioms upper_deficit
#print axioms concat
#print axioms coef_nonneg
#print axioms lower_product
#print axioms upper_product
#print axioms brackets
end
end Mirror149
