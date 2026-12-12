import Mirror149Walsh
open scoped BigOperators Matrix
namespace Mirror149
open Finset Tile148 Diagonal148 Pauli149
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem character_le (S : Finset I) (x : Config I) : chi S x ≤ 1 := by
  nlinarith only [chi_sq S x,sq_nonneg (chi S x-1)]

theorem max_plus {f : Config I → ℝ} (h : Walsh I f) (x : Config I) :
    f x ≤ f plus := by
  induction h with
  | char S =>
    have h : chi S plus=1 := by simp [chi,color,plus,spin]
    rw [h]; exact character_le S x
  | plus _ _ a b => exact add_le_add a b
  | scale hr _ a => exact mul_le_mul_of_nonneg_left a hr

theorem base_nonneg (t q : ℝ) (ht : 0≤t) (lt : t≤1) (hq : 1≤q)
    (E : Finset (I × I)) (x y : Config I) : 0≤normT t q E x y := by
  rw [normT,Matrix.smul_apply,smul_eq_mul,T,Matrix.mul_diagonal,Matrix.diagonal_mul]
  refine mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ?_)
      (Real.sqrt_nonneg _))
  apply prod_nonneg
  intro i _
  cases a : x i <;> cases b : y i <;> norm_num [edge,spin,a,b] <;> linarith

theorem power_nonneg (t q : ℝ) (ht : 0≤t) (lt : t≤1) (hq : 1≤q)
    (E : Finset (I × I)) (n : ℕ) (x y : Config I) : 0≤(normT t q E ^ n) x y := by
  induction n generalizing x y with
  | zero => rw [pow_zero,Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg (fun z _ => mul_nonneg (ih x z) (base_nonneg t q ht lt hq E z y))

def boundary (t q : ℝ) (E : Finset (I × I)) (n : ℕ) (x : Config I) :=
    act x (fun _ => 1) (normT t q E ^ n)

theorem boundary_nonneg (t q : ℝ) (ht : 0≤t) (lt : t≤1) (hq : 1≤q)
    (E : Finset (I × I)) (n : ℕ) (x : Config I) :
    0 ≤ boundary t q E n x :=
  sum_nonneg (fun y _ => mul_nonneg (power_nonneg t q ht lt hq E n x y) zero_le_one)

theorem shifted_bound (t q : ℝ) (ht : 0≤t) (hq : 1≤q)
    (E : Finset (I × I)) (n : ℕ) (G : Config I)
    {f : Config I → ℝ} (h : Walsh I f) :
    act plus (fun x => f (Tile148.flip G x)) (normT t q E ^ n)
      ≤ act plus f (normT t q E ^ n) := by
  induction h with
  | char S =>
    have k := at_plus (cone_power t q ht hq E n (Walsh.char S))
    have h := mul_le_of_le_one_left k (character_le S G)
    simpa only [act,chi_flip,mul_sum,mul_left_comm (chi S G)] using h
  | plus _ _ a b =>
    simpa only [act,mul_add,sum_add_distrib] using add_le_add a b
  | @scale f r hr _ a =>
    simpa only [act,mul_sum,mul_left_comm r] using mul_le_mul_of_nonneg_left a hr

theorem folded (t q : ℝ) (hq : 1≤q) (E : Finset (I × I)) (n : ℕ) (u : Label I) :
    survive (P t q E) n u =
      act plus (fun x => chi u.1 x * boundary t q E n (Tile148.flip u.2 x)) (normT t q E ^ n) := by
  have h (x : Config I) :
      act x (boundary t q E n) (Z u) =
       chi u.1 x * boundary t q E n (Tile148.flip u.2 x) := by
    simp [act,Z,word]
  rw [←read_survival t q hq,act_product,act_product]
  exact congrArg (fun f => act plus f (normT t q E ^ n)) (funext h)

theorem neutral_survival (t q : ℝ) (hq : 1≤q) (E : Finset (I × I)) (n : ℕ) :
    survive (P t q E) n (∅,blank) = boundary t q E (n+n) plus := by
  have neu : Z ((∅,blank) : Label I) = 1 := by
    ext x y
    have h : Tile148.flip blank x=x := by funext i; simp [Tile148.flip,blank]
    simp [Z,word,chi,color,h,Matrix.one_apply]
  rw [←read_survival t q hq,neu,mul_one,boundary,pow_add]

theorem maximum (t q : ℝ) (ht : 0≤t) (lt : t≤1) (hq : 1≤q)
    (E : Finset (I × I)) (n : ℕ) (u : Label I) :
    survive (P t q E) n u ≤ survive (P t q E) n (∅,blank) := by
  rw [folded t q hq,neutral_survival t q hq, boundary,pow_add,act_product]
  refine le_trans ?_ (shifted_bound t q ht hq E n u.2
    (cone_power t q ht hq E n constant))
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (boundary_nonneg _ _ ht lt hq E n _) (character_le u.1 x))
    (power_nonneg _ _ ht lt hq E n plus x)

#print axioms shifted_bound
#print axioms folded
#print axioms neutral_survival
#print axioms maximum
end
end Mirror149
