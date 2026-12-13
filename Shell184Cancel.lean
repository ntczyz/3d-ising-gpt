import Return181Split
namespace Shell184
open Finset

section
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "n" => (Fintype.card I : ℤ)

/-- One forced meeting at (i,d). The competing collision uses the two
remaining slots in the opposite order. -/
theorem residual (i d : I) (ne : i ≠ d) (h₀ h₁ : ℤ) :
    (∑ l : I, (if l = d then h₀ else h₁)) -
    (∑ l : I, if l = i ∨ l = d then 0 else
        ∑ k : I, if k = l then 0 else h₁) =
    h₀ + (3-n)*(n-1)*h₁ := by
  have a : ∀ l : I, (∑ k : I, if k=l then (0:ℤ) else h₁) = (n-1)*h₁ := by
    intro l
    calc
      _ = ∑ k : I, (h₁ - if k=l then h₁ else 0) := by
        apply sum_congr rfl
        intro k _
        split <;> simp
      _ = _ := by simp [sum_sub_distrib]; ring
  have b : (∑ l : I, if l=d then h₀ else h₁) = h₀ + (n-1)*h₁ := by
    calc
      _ = ∑ l : I, (h₁ + if l=d then h₀-h₁ else 0) := by
        apply sum_congr rfl
        intro l _
        split <;> ring
      _ = _ := by simp [sum_add_distrib]; ring
  have c (w : ℤ) : (∑ l : I, if l=i ∨ l=d then 0 else w) = (n-2)*w := by
    calc
      _ = ∑ l : I, (w - (if l=i then w else 0) - (if l=d then w else 0)) := by
        apply sum_congr rfl
        intro l _
        by_cases p : l=i
        · subst l
          simp [ne]
        by_cases q : l=d <;> simp [p,q,Ne.symm ne]
      _ = _ := by simp [sum_sub_distrib]; ring
  simp_rw [a]
  rw [b,c]
  ring

theorem sumIf (p : Prop) [Decidable p] (f : I → ℤ) :
    (∑ i : I, if p then f i else 0) = if p then ∑ i : I, f i else 0 := by
  by_cases h : p <;> simp [h]

/-- Multiplicity of the retracing triples before the meeting test. -/
theorem backtracks (A : I → I → ℤ) :
    (∑ i : I, ∑ d : I, ∑ k : I, ∑ l : I,
       ((if i=d then A k l else 0) + (if k=d then A i l else 0) -
       (if i=d ∧ k=d then A i l else 0))) =
    (2*n-1)*(∑ i : I, ∑ l : I, A i l) := by
  have a (i d k l : I) : (if i=d ∧ k=d then A i l else 0) =
      (if i=d then (if k=d then A i l else 0) else 0) := by split_ifs <;> simp_all
  simp_rw [a,sum_sub_distrib,sum_add_distrib,sumIf]
  simp [sum_ite_eq, sum_ite_eq',sum_const]
  rw [← mul_sum]
  ring

end
#print axioms residual
#print axioms sumIf
#print axioms backtracks
end Shell184
