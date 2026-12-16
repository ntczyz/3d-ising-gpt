import Axis192
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Fixed-density expansion. The input condition for a nontrivial block is
that each used coordinate direction contains two distinct support edges. -/
namespace Width192
open Finset
open scoped BigOperators
noncomputable section
variable {A B I : Type*} [DecidableEq A] [DecidableEq B]

theorem axes (S : Finset B) (col : B → A)
    (pair : ∀ i ∈ S.image col, ∃ x∈S,∃ y∈S,x≠y ∧ col x=i ∧ col y=i) :
    2*(S.image col).card ≤ S.card := by
  have h := card_eq_sum_card_fiberwise (f:=col) (s:=S) (t:=S.image col)
    (fun x hx => mem_image_of_mem col hx)
  have m : (∑ _i ∈ S.image col, (2:ℕ))=2*(S.image col).card := by simp [Nat.mul_comm]
  rw [←m,h]
  refine sum_le_sum ?_
  intro i hi
  obtain ⟨x,hx,y,hy,hn,ex,ey⟩ := pair i hi
  have sub : ({x,y} : Finset B) ⊆ S.filter (fun t => col t=i) := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact mem_filter.mpr ⟨hx,ex⟩
    · exact mem_filter.mpr ⟨hy,ey⟩
  simpa [hn] using card_le_card sub

variable (T : Finset I) (m : I → ℕ) (U : I → Finset A)

def ok := ∀ i∈T, m i=1 ∧ (U i).card=1 ∨ 2*(U i).card≤m i

theorem excess (valid : ok T m U) (h : ℕ)
    (cost : (∑ i∈T,m i) ≤ (T.biUnion U).card+h) :
    (∑ i∈T,(m i-(U i).card)) ≤ h := by
  have n : ∀ i∈T,(U i).card≤m i := by
    intro i hi
    have := valid i hi
    omega
  have sub : (∑ i∈T,(m i-(U i).card))+(∑ i∈T,(U i).card) = (∑ i∈T,m i) := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun i hi => Nat.sub_add_cancel (n i hi))
  have e : (T.biUnion U).card≤∑ i∈T,(U i).card := Finset.card_biUnion_le
  omega

theorem width (valid : ok T m U) (h : ℕ)
    (cost : (∑ i∈T,m i) ≤ (T.biUnion U).card+h) :
    ∀ i∈T,m i≤max 1 (2*h) ∧ (U i).card≤max 1 h := by
  intro i hi
  have a := excess T m U valid h cost
  have b : m i-(U i).card ≤ h := le_trans
    (single_le_sum (fun j _ => Nat.zero_le (m j-(U j).card)) hi) a
  have c := valid i hi
  omega

theorem truncation {C : Type*} (terms : Finset C) (index : C → Finset I)
    (ord : C → I → ℕ) (support : C → I → Finset A) (weight : C → ℝ)
    (valid : ∀ t∈terms, ok (index t) (ord t) (support t)) (h : ℕ)
    (cost : ∀ t∈terms, (∑ i∈index t,ord t i) ≤ ((index t).biUnion (support t)).card+h) :
    (∑ t∈terms,weight t) =
    ∑ t ∈ terms.filter (fun t => ∀ i∈index t,ord t i≤max 1 (2*h) ∧
        (support t i).card≤max 1 h),weight t := by
  have e : terms.filter (fun t => ∀ i∈index t,ord t i≤max 1 (2*h) ∧
        (support t i).card≤max 1 h) = terms := by
    apply filter_true_of_mem
    intro t ht
    exact width _ _ _ (valid t ht) h (cost t ht)
  rw [e]

theorem first_loss (j : ℕ) (a : ℝ) (hj : 0<j) (ha : 0<a) :
    0 < (2:ℝ)*j*a := by
  have hn : (0:ℝ)<j := by exact_mod_cast hj
  exact mul_pos (mul_pos (by norm_num) hn) ha

#print axioms axes
#print axioms excess
#print axioms width
#print axioms truncation
#print axioms first_loss
end
end Width192
