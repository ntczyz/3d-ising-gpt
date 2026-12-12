import Mirror150Renew
open scoped BigOperators Matrix
open Finset
noncomputable section
namespace Mirror150
variable {α : Type*} [Fintype α] [DecidableEq α]

structure Stable (A : Sq α) (f : α → α) (c : ℝ) : Prop where
  pos : Positive A
  right : ∀ x y, A x y ≤ c * A x (f y)
  left : ∀ x y, A x y ≤ c * A (f x) y

namespace Stable
variable {A B : Sq α} {f : α → α} {c : ℝ}

theorem add (a : Stable A f c) (b : Stable B f c) : Stable (A+B) f c where
  pos x y := add_nonneg (a.pos x y) (b.pos x y)
  right x y := by simpa only [Matrix.add_apply,mul_add] using add_le_add (a.right x y) (b.right x y)
  left x y := by simpa only [Matrix.add_apply,mul_add] using add_le_add (a.left x y) (b.left x y)

theorem mul (a : Stable A f c) (b : Stable B f c) : Stable (A*B) f c where
  pos := positive_mul a.pos b.pos
  right x y := by
    simp only [Matrix.mul_apply,mul_sum]
    apply sum_le_sum
    intro z _
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (b.right z y) (a.pos x z)
  left x y := by
    simp only [Matrix.mul_apply,mul_sum]
    apply sum_le_sum
    intro z _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (a.left x z) (b.pos z y)

theorem scale (a : Stable A f c) {z : ℝ} (hz : 0 ≤ z) : Stable (z • A) f c where
  pos x y := mul_nonneg hz (a.pos x y)
  right x y := by
    simp only [Matrix.smul_apply,smul_eq_mul,mul_left_comm c z]
    exact mul_le_mul_of_nonneg_left (a.right x y) hz
  left x y := by
    simp only [Matrix.smul_apply,smul_eq_mul,mul_left_comm c z]
    exact mul_le_mul_of_nonneg_left (a.left x y) hz

theorem left_gate (a : Stable A f c) {p : α → Bool} (hp : ∀ x, p (f x) = p x) :
    Stable (gate p * A) f c where
  pos := positive_mul (positive_gate _) a.pos
  right x y := by
    cases e : p x <;> simp [gate,Matrix.diagonal_mul,e,a.right x y]
  left x y := by
    cases e : p x <;> simp [gate,Matrix.diagonal_mul,hp,e,a.left x y]

theorem right_gate (a : Stable A f c) {p : α → Bool} (hp : ∀ x, p (f x) = p x) :
    Stable (A * gate p) f c where
  pos := positive_mul a.pos (positive_gate _)
  right x y := by
    cases e : p y <;> simp [gate,Matrix.mul_diagonal,hp,e,a.right x y]
  left x y := by
    cases e : p y <;> simp [gate,Matrix.mul_diagonal,e,a.left x y]

theorem excursion (a : Stable A f c) {p : α → Bool} (hp : ∀ x, p (f x) = p x) (n : ℕ) :
    Stable (first A p n) f c := by
  have h : Stable ((A * gate (off p))^n * A) f c := by
    induction n with
    | zero => simpa using a
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (a.right_gate (p:=off p) (fun x => by simp [off,hp])).mul ih
  rw [first,mul_assoc (gate p) _ A]
  exact (h.left_gate hp).right_gate hp

theorem sum {ι : Type*} {M : ι → Sq α} {s : Finset ι} (h : ∀ i ∈ s, Stable (M i) f c) :
    Stable (∑ i ∈ s, M i) f c where
  pos x y := by rw [Matrix.sum_apply]; exact sum_nonneg (fun i hi => (h i hi).pos x y)
  right x y := by
    simp only [Matrix.sum_apply,mul_sum]
    exact sum_le_sum (fun i hi => (h i hi).right x y)
  left x y := by
    simp only [Matrix.sum_apply,mul_sum]
    exact sum_le_sum (fun i hi => (h i hi).left x y)

theorem compare (a : Stable A f c) (hf : Function.Involutive f) {p : α → Bool}
    (hp : ∀ x, p (f x) = !(p x)) (x y : α) :
    (A * gate p * A) x y ≤ c^2 * (A * gate (off p) * A) x y := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  rw [mul_sum]
  let e : α ≃ α := ⟨f,f,hf,hf⟩
  rw [←Equiv.sum_comp e (fun z => c^2 * ((A * gate (off p)) x z * A z y))]
  apply sum_le_sum
  intro z _
  change (A * gate p) x z * A z y ≤ c^2 * ((A * gate (off p)) x (f z) * A (f z) y)
  cases h : p z
  · simp [gate,off,Matrix.mul_diagonal,hp,h]
  simp only [gate,off,Matrix.mul_diagonal,hp,h,Bool.not_true,Bool.not_false,if_true,mul_one]
  have t := mul_le_mul (a.right x z) (a.left z y) (a.pos z y)
      (le_trans (a.pos x z) (a.right x z))
  convert t using 1
  ring

def chance (c : ℝ) := (1 + c^2)⁻¹

theorem sandwich (a : Stable A f c) (hf : Function.Involutive f) {p : α → Bool}
    (hp : ∀ x, p (f x) = !(p x)) (x y : α) :
    chance c * (A ^ (2:ℕ)) x y ≤ (A * gate p * A) x y ∧
      (A * gate p * A) x y ≤ (1-chance c) * (A ^ (2:ℕ)) x y := by
  have t : (A * gate p * A) x y + (A * gate (off p) * A) x y = (A ^ (2:ℕ)) x y := by
    rw [←Matrix.add_apply, ←add_mul, ←mul_add,partition,mul_one,pow_two]
  have s := a.compare hf hp x y
  have u := a.compare hf (p:=off p) (fun z => by simp [off,hp]) x y
  have k : off (off p) = p := by funext z; simp [off]
  rw [k] at u
  rw [chance,sub_mul,one_mul]
  have hc : 0 < 1+c^2 := by positivity
  constructor
  · rw [inv_mul_le_iff hc]
    nlinarith only [t,u]
  · rw [le_sub_iff_add_le,add_comm,←le_sub_iff_add_le,inv_mul_le_iff hc]
    rw [←t,add_sub_cancel_left]
    nlinarith only [s]

#print axioms excursion
#print axioms sandwich
end Stable
end Mirror150
