import Mirror150Anchor
import ReturnChain150
open scoped BigOperators Matrix
open Finset Pauli149 Tile148 Return150
noncomputable section
namespace Mirror150.Anchor
variable {α : Type*} [Fintype α] [DecidableEq α]

def Bias (A : Sq α) (f : α → α) (r : α → Prop) (c : ℝ) :=
  ∀ x y, r y → A x y ≤ c * A x (f y)

variable {A B : Sq α} {f : α → α} {r : α → Prop} {c : ℝ}

theorem Bias.mult (b : Bias B f r c) (a : Positive A) :
    Bias (A*B) f r c := by
  intro x y hy
  simp only [Matrix.mul_apply,mul_sum]
  apply sum_le_sum
  intro z _
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (b _ _ hy) (a x z)

theorem Bias.scale (a : Bias A f r c) {z : ℝ} (hz : 0≤z) : Bias (z • A) f r c := by
  intro x y hy
  simp only [Matrix.smul_apply,smul_eq_mul,mul_left_comm c z]
  exact mul_le_mul_of_nonneg_left (a _ _ hy) hz

theorem Bias.project (a : Bias A f r c) {p : α → Bool} (hp : ∀ x, p (f x) = p x) :
    Bias (A*gate p) f r c := by
  intro x y hy
  cases e : p y <;> simp [gate,Matrix.mul_diagonal,hp,e,a x y hy]

theorem Bias.reduce (a : Bias A f r c) (nn : Positive A) {p : α → Bool}
    (hp : ∀ x, p (f x) = p x) (R : ℕ) : Bias (Return150.cut A p R) f r c := by
  intro x y hy
  rw [cut_sum,Matrix.sum_apply,Matrix.sum_apply,mul_sum]
  apply sum_le_sum
  intro j _
  have h := positive_mul (positive_gate p) (positive_power (positive_mul nn (positive_gate (off p))) j)
  exact ((a.mult h).project hp) _ _ hy

theorem Bias.eigen (a : Bias A f r c) (sym : Aᵀ=A) {h : α → ℝ} (hn : ∀ x, 0≤h x)
    {u : ℝ} (hu : 0<u) (he : A *ᵥ h=u • h) (x : α) (hr : r x) :
    h x ≤ c*h (f x) := by
  have b : (A *ᵥ h) x ≤ c * (A *ᵥ h) (f x) := by
    rw [←sym]
    simp only [Matrix.mulVec,Matrix.dotProduct,mul_sum,Matrix.transpose_apply]
    apply sum_le_sum
    intro z _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (a z _ hr) (hn z)
  rw [he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm c u] at b
  exact le_of_mul_le_mul_left b hu

theorem Bias.hit (a : Bias A f r c) (nn : Positive A) (hf : Function.Involutive f)
    {s p : α → Bool} (supp : Supported A s) (hp : ∀ x, p (f x) = !(p x))
    (guard : ∀ x, s x=true → p x=false → r x)
    {h : α → ℝ} (hn : ∀ x, 0 ≤ h x) (hb : ∀ x, r x → h x ≤ c * h (f x)) :
    Hit A p h (delta c) := by
  intro x
  have key : ((A * gate (off p)) *ᵥ h) x ≤ c^2 * ((A * gate p) *ᵥ h) x := by
    simp only [Matrix.mulVec,Matrix.dotProduct,mul_sum]
    let e : α ≃ α := ⟨f,f,hf,hf⟩
    rw [←Equiv.sum_comp e (fun z => c^2 * ((A * gate p) x z * h z))]
    apply sum_le_sum
    intro z _
    change (A * gate (off p)) x z * h z ≤ c^2 * ((A * gate p) x (f z) * h (f z))
    cases b : p z
    · simp only [gate,off,Matrix.mul_diagonal,hp,b,Bool.not_false,if_true,mul_one]
      cases k : s z
      · rw [supp _ _ k,zero_mul]
        exact mul_nonneg (sq_nonneg _) (mul_nonneg (nn _ _) (hn _))
      have g := guard z k b
      have u := mul_le_mul (a x z g) (hb z g) (hn z) (le_trans (nn x z) (a x z g))
      convert u using 1
      ring
    · simp [gate,off,Matrix.mul_diagonal,hp,b]
  have v := congrFun (head A p h) x
  rw [Pi.add_apply] at v
  rw [Return150.delta,sub_sub_cancel,Stable.chance,inv_mul_le_iff (by positivity : 0<1+c^2),←v,add_mul,one_mul]
  exact add_le_add_left key _

#print axioms Bias.reduce
#print axioms Bias.eigen
#print axioms Bias.hit
end Mirror150.Anchor
