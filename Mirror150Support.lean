import Mirror150Trunc
open scoped BigOperators Matrix
open Finset
noncomputable section
namespace Mirror150
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem slide_power (A B : Sq α) (n : ℕ) : (A * B)^n * A = A * (B * A)^n := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc,ih,pow_succ']
    simp only [mul_assoc]

theorem first_symmetric {A : Sq α} (sym : Aᵀ=A) (p : α → Bool) (j : ℕ) :
    (first A p j)ᵀ = first A p j := by
  have d (r : α → Bool) : (gate r)ᵀ=gate r := Matrix.diagonal_transpose _
  simp only [first,Matrix.transpose_mul,Matrix.transpose_pow,d,sym]
  rw [mul_assoc (gate p),slide_power,mul_assoc,mul_assoc]

theorem trunc_symmetric {A : Sq α} (sym : Aᵀ=A) (p : α → Bool) (R : ℕ) :
    (trunc A p R)ᵀ = trunc A p R := by
  unfold trunc
  rw [Matrix.transpose_sum]
  exact sum_congr rfl (fun j _ => first_symmetric sym p j)

theorem trunc_positive {A : Sq α} (ha : Positive A) (p : α → Bool) (R : ℕ) :
    Positive (trunc A p R) := by
  intro i j
  rw [trunc,Matrix.sum_apply]
  exact sum_nonneg (fun k _ => positive_first ha p k i j)

theorem trunc_dominates {A : Sq α} (ha : Positive A) {p : α → Bool} {R : ℕ}
    (hr : 0<R) {x y : α} (hx : p x=true) (hy : p y=true) :
    A x y ≤ trunc A p R x y := by
  rw [trunc,Matrix.sum_apply]
  have e : first A p 0 x y=A x y := by
    simp [first,gate,Matrix.diagonal_mul,Matrix.mul_diagonal,hx,hy]
  exact le_trans e.symm.le (single_le_sum (f:=fun j => first A p j x y)
    (fun j _ => positive_first ha p j x y) (mem_range.mpr hr))

theorem trunc_strict {A : Sq α} (ha : Positive A) {s : α → Bool}
    (hs : ∀ x y, s x=true → s y=true → 0 < A x y) (p : α → Bool) {R : ℕ}
    (hr : 0<R) (x y : α) (hx : (s x && p x)=true) (hy : (s y && p y)=true) :
    0 < trunc A p R x y := by
  obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp hx
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp hy
  exact (hs x y u a).trans_le (trunc_dominates ha hr v b)

theorem trunc_support {A : Sq α} {s : α → Bool} (hs : ∀ x y, s y=false → A x y=0)
    (p : α → Bool) (R : ℕ) (x y : α) (hy : (s y && p y)=false) :
    trunc A p R x y = 0 := by
  rw [trunc,Matrix.sum_apply]
  apply sum_eq_zero
  intro j _
  cases h : p y
  · simp [first,gate,Matrix.mul_diagonal,h]
  · have z : s y=false := by simpa [h] using hy
    rw [first,gate,Matrix.mul_diagonal,Matrix.mul_apply]
    simp [hs _ y z]

#print axioms trunc_symmetric
#print axioms trunc_strict
#print axioms trunc_support
end Mirror150
