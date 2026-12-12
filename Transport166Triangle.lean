import Transport166Reflect
import Mathlib.Data.Finset.Lattice
open Finset Gate165 Classical
open scoped BigOperators
noncomputable section
namespace Transport166
variable {I : Type} [Fintype I] [DecidableEq I]

def row (t : ℝ) (z : Finset I → I → State Port) (q s : Finset I) :=
  ∏ i, if i∈q ↔ i∈s then Gate165.cube t (z q i) else joined true t (z q i)

theorem triangular (t : ℝ) (z : Finset I → I → State Port) {q s : Finset I}
    (h : ∀ i, i∉q → ∃ d, z q i ∘ perm d=z q i ∧ z q i (pin d)≠z q i (other d))
    (u : ¬s⊆q) : row t z q s=0 := by
  obtain ⟨i,hs,hq⟩ := not_subset.mp u
  obtain ⟨d,e,k⟩ := h i hq
  exact prod_eq_zero (mem_univ i) (by simp [hs,hq,zero t d (z q i) e k])

theorem independent (t : ℝ) (C : Finset (Finset I)) (z : Finset I → I → State Port)
    (h : ∀ q∈C, ∀ i, i∉q → ∃ d, z q i ∘ perm d=z q i ∧ z q i (pin d)≠z q i (other d))
    (p : ∀ q∈C, ∀ i, Gate165.cube t (z q i)≠0)
    (c : Finset I → ℝ) (e : ∀ q∈C, ∑ s∈C, c s*row t z q s=0) :
    ∀ q∈C,c q=0 := by
  intro b hb
  by_contra k
  obtain ⟨q,u,m⟩ := exists_min_image (C.filter (fun s => c s≠0)) Finset.card
    ⟨b,mem_filter.mpr ⟨hb,k⟩⟩
  obtain ⟨hq,nq⟩ := mem_filter.mp u
  have f := e q hq
  rw [sum_eq_single q] at f
  · apply nq
    refine (mul_eq_zero.mp f).resolve_right ?_
    simp only [row,iff_self,if_true]
    exact prod_ne_zero_iff.mpr (fun i _ => p q hq i)
  · intro s hs ne
    by_cases l : c s=0
    · rw [l,zero_mul]
    have sub : ¬s⊆q := fun a => ne (eq_of_subset_of_card_le a
      (m s (mem_filter.mpr ⟨hs,l⟩)))
    rw [triangular t z (h q hq) sub,mul_zero]
  · exact fun n => False.elim (n hq)

#print axioms triangular
#print axioms independent
end Transport166
