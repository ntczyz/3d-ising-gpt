import Yang192
import Mathlib.Data.Complex.Abs
import Mathlib.Tactic.FieldSimp

/-! The probability of one plus spin, continued to complex fugacities,
has real part greater than 1/2. Earlier plus spins may be fixed by
putting their fugacities equal to zero. -/
namespace Pin192
open Circle192 Asano192 Finset Complex
open scoped BigOperators
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
variable (a b : E → V) (q : E → ℝ) (F : Finset E)

def pin (z : V → ℂ) (i : V) : V → ℂ := fun j => if j=i then 0 else z j
def ratio (z : V → ℂ) (i : V) := Z a b q F (pin z i) / Z a b q F z

theorem pos_re (A Y : ℂ) (e : A+Y≠0) (h : normSq Y < normSq A) :
    1/2 < (A/(A+Y)).re := by
  have p := normSq_pos.mpr e
  rw [div_re,←add_div,div_lt_div_iff (by norm_num) p]
  simp only [normSq_apply,add_re,add_im] at *
  linarith only [h]

theorem slope (A B z : ℂ) (p : ∀ x, inside x → A+B*x≠0) (hz : inside z) :
    1/2 < (A/(A+B*z)).re := by
  have g : A≠0 := by simpa using p 0 (by norm_num [inside])
  have u := affine A B p
  apply pos_re _ _ (p z hz)
  rw [normSq_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right u (normSq_nonneg _))
  simpa using mul_lt_mul_of_pos_left hz (normSq_pos.mpr g)

def other (z : V → ℂ) (i : V) :=
  ∑ S : Finset V, if i∈S then wt a b q F S * site (S.erase i) z else 0

theorem isolate (z : V → ℂ) (i : V) (y : ℂ) :
    Z a b q F (Function.update z i y)=Z a b q F (pin z i)+other a b q F z i*y := by
  rw [Z,Z,other,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro S _
  have g (T : Finset V) (u : i∉T) :
      site T (Function.update z i y)=site T z ∧ site T (pin z i)=site T z := by
    constructor <;> apply prod_congr rfl <;> intro j hj <;>
      have n : j≠i := fun e => u (e ▸ hj) <;> simp [Function.update,pin,n]
  by_cases h : i∈S
  · have e := g (S.erase i) (not_mem_erase i S)
    rw [if_pos h]
    unfold site at *
    rw [←mul_prod_erase S (Function.update z i y) h,←mul_prod_erase S (pin z i) h,
      show Function.update z i y i = y by simp [Function.update],show pin z i i = 0 by simp [pin],e.1]
    ring
  · rw [if_neg h,(g _ h).1,(g _ h).2];ring

theorem physical (simple : ∀ i∈F,a i≠b i)
    (p : ∀ i∈F,0≤q i) (k : ∀ i∈F,q i≤1)
    (z : V → ℂ) (hz : ∀ j,inside (z j)) (i : V) : 1/2 < (ratio a b q F z i).re := by
  have f (y : ℂ) (hy : inside y) : Z a b q F (pin z i)+other a b q F z i*y ≠ 0 := by
    rw [←isolate]
    apply ferromagnetic a b q F simple p k
    intro j
    by_cases h : j=i
    · subst j; simpa [Function.update] using hy
    · simpa [Function.update,h] using hz j
  have s := slope _ _ _ f (hz i)
  rw [←isolate,Function.update_eq_self] at s
  exact s

theorem pair_product (P H : ℂ) : 1-4*P+4*P*H=1+4*P*(H-1) := by ring

theorem convolution (P H : ℕ → ℂ) (u : ∀ k, Complex.abs (P k)≤1)
    (v : ∀ k,Complex.abs (H k)≤1) (k : ℕ) :
    Complex.abs (∑ j ∈ range k, P j*H (k-j)) ≤ (k:ℝ) := by
  apply le_trans (AbsoluteValue.sum_le _ _ _)
  apply le_trans (b:=∑ _j ∈ range k, (1:ℝ))
  · apply sum_le_sum
    intro i _
    rw [map_mul]
    exact le_trans (mul_le_mul (u i) (v _) (Complex.abs.nonneg _) zero_le_one)
      (by norm_num)
  · simp

#print axioms pos_re
#print axioms slope
#print axioms isolate
#print axioms physical
#print axioms pair_product
#print axioms convolution
end
end Pin192
