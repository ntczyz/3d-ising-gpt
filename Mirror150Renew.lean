import Mirror149Bounds
open scoped BigOperators Matrix
open Finset
noncomputable section
namespace Mirror150
variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev Sq (α : Type*) := Matrix α α ℝ

def gate (p : α → Bool) : Sq α :=
  Matrix.diagonal (fun x => if p x then 1 else 0)
def off (p : α → Bool) : α → Bool := fun x => !(p x)
def sector (K : Sq α) (p : α → Bool) (n : ℕ) := gate p * K^n * gate p
-- Index j means j missed intermediate layers, so j+1 true steps.
def first (K : Sq α) (p : α → Bool) (j : ℕ) :=
  gate p * (K * gate (off p))^j * K * gate p

theorem idempotent (p : α → Bool) : gate p * gate p = gate p := by
  rw [gate,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext x
  cases e : p x <;> simp [e]

theorem partition (p : α → Bool) : gate p + gate (off p) = 1 := by
  ext x y
  by_cases h : x=y
  · subst y
    cases e : p x <;> simp [gate,off,e]
  · simp [gate,Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h,h]

theorem disjoint (p : α → Bool) : gate (off p) * gate p = 0 := by
  rw [gate,gate,Matrix.diagonal_mul_diagonal]
  have h : (fun x => (if off p x then (1:ℝ) else 0) * (if p x then 1 else 0)) =
      fun _ => 0 := by
    funext x
    cases e : p x <;> simp [off,e]
  rw [h,Matrix.diagonal_zero]

theorem plain (K : Sq α) (p : α → Bool) (n : ℕ) :
    K^(n+1) * gate p =
      ∑ j ∈ range (n+1), (K * gate (off p))^j * K * gate p * (K^(n-j) * gate p) := by
  induction n with
  | zero => simp [idempotent,←mul_assoc K]; rw [mul_assoc,idempotent]
  | succ n ih =>
    rw [sum_range_succ']
    have e : K^(n+1+1) * gate p =
        K * gate (off p) * (K^(n+1) * gate p) + K * gate p * (K^(n+1) * gate p) := by
      rw [←add_mul,←mul_add,add_comm (gate (off p)),partition,mul_one,←mul_assoc,←pow_succ']
    rw [e]
    congr 1
    · rw [ih,Matrix.mul_sum]
      apply sum_congr rfl
      intro j _
      rw [pow_succ',Nat.succ_sub_succ_eq_sub]
      simp only [mul_assoc]
    · simp

theorem renewal (K : Sq α) (p : α → Bool) (n : ℕ) :
    sector K p (n+1) = ∑ j ∈ range (n+1), first K p j * sector K p (n-j) := by
  unfold sector first
  rw [mul_assoc,plain,Matrix.mul_sum]
  apply sum_congr rfl
  intro j _
  have h (X : Sq α) : gate p * (gate p * X) = gate p * X := by
    rw [←mul_assoc,idempotent]
  simp only [mul_assoc,h]

def Positive (K : Sq α) := ∀ x y, 0 ≤ K x y
theorem positive_mul {K L : Sq α} (a : Positive K) (b : Positive L) :
    Positive (K * L) := by
  intro x y
  exact sum_nonneg (fun i _ => mul_nonneg (a x i) (b i y))

theorem positive_gate (p : α → Bool) : Positive (gate p) := by
  intro x y
  by_cases h : x=y
  · subst y
    rw [gate,Matrix.diagonal_apply_eq]
    split <;> norm_num
  · rw [gate,Matrix.diagonal_apply_ne _ h]

theorem positive_power {K : Sq α} (h : Positive K) (n : ℕ) : Positive (K^n) := by
  induction n with
  | zero => intro x y; rw [pow_zero,Matrix.one_apply]; split <;> norm_num
  | succ n ih => rw [pow_succ]; exact positive_mul ih h

theorem positive_first {K : Sq α} (h : Positive K) (p : α → Bool) (n : ℕ) :
    Positive (first K p n) :=
  positive_mul (positive_mul (positive_mul (positive_gate _)
    (positive_power (positive_mul h (positive_gate _)) _)) h) (positive_gate _)

#print axioms partition
#print axioms renewal
#print axioms positive_first
end Mirror150
