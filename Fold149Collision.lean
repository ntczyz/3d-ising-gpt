import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
namespace Fold149Collision
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

-- p_j is an edge's conditional open probability. Unused slots have p_j=1.
def trial (p : J → ℝ) (x : J → Bool) :=
    ∏ j, if x j then p j else 1-p j

def allOpen (J : Type*) : J → Bool := fun _ => true

def survive (x : J → Bool) : ℝ := if x=allOpen J then 0 else 1

theorem even_edge (c s : ℝ) (hc : 0 < c) (h : c^2-s^2=1) :
    1-1/c^2=(s/c)^2 := by
  rw [div_pow]
  field_simp
  linarith

theorem trial_nonneg (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hu : ∀ j, p j ≤ 1)
    (x : J → Bool) : 0 ≤ trial p x := by
  apply prod_nonneg
  intro j _
  split
  · exact hp j
  · exact sub_nonneg.mpr (hu j)

theorem normalize (p : J → ℝ) : (∑ x, trial p x)=1 := by
  have he := Finset.prod_univ_sum (fun _ : J => (univ : Finset Bool))
    (fun j z => if z then p j else 1-p j)
  rw [Fintype.piFinset_univ] at he
  unfold trial
  rw [← he]
  apply prod_eq_one
  intro i _
  simp [Fintype.sum_bool]

theorem fail_one (p : J → ℝ) :
    (∑ x, trial p x * survive x) = 1 - ∏ j, p j := by
  have e : ∀ x, trial p x * survive x =
      trial p x - (if x=allOpen J then trial p x else 0) := by
    intro x
    unfold survive
    split <;> simp
  simp only [e,Finset.sum_sub_distrib,normalize]
  simp [trial,allOpen]

theorem fail_all (p : I → J → ℝ) :
    (∑ y : I → J → Bool, (∏ i, trial (p i) (y i)) * ∏ i, survive (y i)) =
      ∏ i, (1 - ∏ j, p i j) := by
  have he := Finset.prod_univ_sum (fun _ : I => (univ : Finset (J → Bool)))
    (fun i z => trial (p i) z * survive z)
  rw [Fintype.piFinset_univ] at he
  simp only [← Finset.prod_mul_distrib,← he,fail_one]

-- r may condition on all the remaining edges. If one selected bridge
-- is completely open, disconnection is impossible.
theorem survival_bound (p : I → J → ℝ) (t : ℝ)
    (hp : ∀ i j, t^2 ≤ p i j) (hu : ∀ i j, p i j ≤ 1)
    (r : (I → J → Bool) → ℝ) (hr : ∀ y, r y ≤ 1)
    (hz : ∀ y i, y i = allOpen J → r y = 0) :
    (∑ y, (∏ i,trial (p i) (y i)) * r y) ≤
      (1-t^(2*Fintype.card J))^(Fintype.card I) := by
  calc
    _ ≤ ∑ y : I → J → Bool, (∏ i, trial (p i) (y i)) * ∏ i, survive (y i) := by
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left
      · by_cases e : ∃ i, y i=allOpen J
        · obtain ⟨i,hi⟩ := e
          rw [hz y i hi]
          apply prod_nonneg
          intro k _
          unfold survive
          split <;> norm_num
        · have h : ∀ i, y i ≠ allOpen J := not_exists.mp e
          simpa [survive,h] using hr y
      · exact prod_nonneg (fun i _ => trial_nonneg _ (fun j =>
          (sq_nonneg _).trans (hp i j)) (hu i) _)
    _ = ∏ i, (1-∏ j, p i j) := fail_all p
    _ ≤ ∏ _ : I, (1-t^(2*Fintype.card J)) := by
      apply prod_le_prod
      · intro i _
        apply sub_nonneg.mpr
        have h := Finset.prod_le_prod (s:= (univ : Finset J)) (f:=p i) (g:=fun _ => (1:ℝ))
          (fun j _ => (sq_nonneg _).trans (hp i j)) (fun j _ => hu i j)
        simpa using h
      · intro i _
        apply sub_le_sub_left
        rw [pow_mul,← Finset.card_univ,← Finset.prod_const]
        exact prod_le_prod (fun _ _ => sq_nonneg _) (fun j _ => hp i j)
    _ = _ := by rw [prod_const,card_univ]

theorem weighted_bound (w f : I → ℝ) (q : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, f i ≤ q) :
    (∑ i, w i*f i) ≤ (∑ i, w i)*q := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hw i))

theorem exponential_compare (x y a b : ℝ) (hy : 0<y) (ha : 0<a)
    (h : ∀ n : ℕ, a*x^n ≤ b*y^n) : x ≤ y := by
  by_contra hu
  have hup : 1 < x/y := (one_lt_div hy).mpr (lt_of_not_ge hu)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/a) hup
  rw [div_pow,div_lt_div_iff ha (pow_pos hy n)] at hn
  linarith [h n]

theorem quantitative_gap (a₀ a₁ b₀ c C q : ℝ) (h₀ : 0<a₀) (h₁ : 0<a₁)
    (hb : 0<b₀) (hc : 0<c) (hq : 0<q)
    (h : ∀ d : ℕ, 1 ≤ d →
      c*(a₁/a₀)^d ≤ C*q^(d+1)*(b₀/a₀)^(2*d)) :
    a₀*a₁ ≤ q*b₀^2 := by
  have main : a₁/a₀ ≤ q*(b₀/a₀)^2 := by
    apply exponential_compare _ _ (c*(a₁/a₀)) (C*q^2*(b₀/a₀)^2)
      (by positivity) (by positivity)
    intro n
    have hi := h (n+1) (Nat.le_add_left _ _)
    rw [pow_mul,pow_succ, pow_succ q, pow_succ q, pow_succ ((b₀/a₀)^2)] at hi
    rw [mul_pow]
    convert hi using 1 <;> ring
  rw [div_pow,← mul_div_assoc,div_le_div_iff h₀ (pow_pos h₀ _)] at main
  apply le_of_mul_le_mul_right _ h₀
  linarith

theorem collision_gap (a₀ a₁ b₀ c C t : ℝ) (D : ℕ)
    (h₀ : 0<a₀) (h₁ : 0<a₁) (hb : 0<b₀) (hc : 0<c)
    (ht : 0<t) (ht1 : t<1) (hd : 0<D)
    (h : ∀ d : ℕ, 1 ≤ d →
      c*(a₁/a₀)^d ≤ C*(1-t^(2*D))^(d+1)*(b₀/a₀)^(2*d)) :
    a₀*a₁ ≤ (1-t^(2*D))*b₀^2 ∧ a₀*a₁ < b₀^2 := by
  have hq : 0 < 1-t^(2*D) := sub_pos.mpr (pow_lt_one ht.le ht1 (by omega))
  have e := quantitative_gap a₀ a₁ b₀ c C _ h₀ h₁ hb hc hq h
  exact ⟨e,e.trans_lt (mul_lt_of_lt_one_left (pow_pos hb 2) (sub_lt_self _ (pow_pos ht _)))⟩

#print axioms exponential_compare
#print axioms weighted_bound
#print axioms quantitative_gap
#print axioms collision_gap
#print axioms even_edge
#print axioms normalize
#print axioms fail_one
#print axioms fail_all
#print axioms survival_bound
end
end Fold149Collision
