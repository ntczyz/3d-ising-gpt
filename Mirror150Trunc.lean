import Mirror150Stable
open scoped BigOperators Matrix
open Finset
noncomputable section
namespace Mirror150
variable {α : Type*} [Fintype α] [DecidableEq α]

def trunc (K : Sq α) (p : α → Bool) (R : ℕ) :=
  ∑ j ∈ range R, first K p j

namespace Stable
variable {A : Sq α} {f : α → α} {c : ℝ}

theorem truncation (a : Stable A f c) {p : α → Bool} (hp : ∀ x, p (f x) = p x)
    (R : ℕ) : Stable (trunc A p R) f c :=
  Stable.sum (fun i _ => a.excursion hp i)

theorem vec (a : Stable A f c) {h : α → ℝ} (hn : ∀ x, 0 ≤ h x) (x : α) :
    (A *ᵥ h) x ≤ c * (A *ᵥ h) (f x) := by
  simp only [Matrix.mulVec,Matrix.dotProduct,mul_sum]
  apply sum_le_sum
  intro z _
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (a.left x z) (hn z)

theorem eigen (a : Stable A f c) {h : α → ℝ} (hn : ∀ x, 0 ≤ h x)
    {r : ℝ} (hr : 0<r) (he : A *ᵥ h = r • h) (x : α) :
    h x ≤ c * h (f x) := by
  have u := a.vec hn x
  rw [he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm c r] at u
  exact le_of_mul_le_mul_left u hr

theorem hit (a : Stable A f c) (hf : Function.Involutive f) {p : α → Bool}
    (hp : ∀ x, p (f x) = !(p x)) {h : α → ℝ}
    (hn : ∀ x, 0 ≤ h x) (hb : ∀ x, h x ≤ c * h (f x)) (x : α) :
    chance c * (A *ᵥ h) x ≤ ((A * gate p) *ᵥ h) x := by
  have key : ((A * gate (off p)) *ᵥ h) x ≤ c^2 * ((A * gate p) *ᵥ h) x := by
    simp only [Matrix.mulVec,Matrix.dotProduct,mul_sum]
    let e : α ≃ α := ⟨f,f,hf,hf⟩
    rw [←Equiv.sum_comp e (fun z => c^2 * ((A * gate p) x z * h z))]
    apply sum_le_sum
    intro z _
    change (A * gate (off p)) x z * h z ≤ c^2 * ((A * gate p) x (f z) * h (f z))
    cases b : p z
    · simp only [gate,off,Matrix.mul_diagonal,hp,b,Bool.not_false,if_true,mul_one]
      have t := mul_le_mul (a.right x z) (hb z) (hn z) (le_trans (a.pos x z) (a.right x z))
      convert t using 1
      ring
    · simp [gate,off,Matrix.mul_diagonal,hp,b]
  have s : ((A * gate p) *ᵥ h) x + ((A * gate (off p)) *ᵥ h) x = (A *ᵥ h) x := by
    rw [←Pi.add_apply,←Matrix.add_mulVec,←mul_add,partition,mul_one]
  have hc : 0 < 1+c^2 := by positivity
  rw [chance,inv_mul_le_iff hc,←s,add_mul,one_mul]
  exact add_le_add_left key _

#print axioms truncation
#print axioms vec
#print axioms eigen
#print axioms hit
end Stable
end Mirror150
