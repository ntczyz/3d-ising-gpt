import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false
namespace Lattice220
open Finset
variable {V W : Type} [Fintype V] [DecidableEq W]

-- All shared neighbours lie in S. Among them only P are positive.
theorem completion (N : V→Finset W) (S P : Finset W) (k : V→ℕ) (j : P⊆S)
    (a : ∀i,(N i∩P).card≤k i) (l : ∀i,k i≤(N i∩P).card+(N i \ S).card)
    (c : ∀i j w,i≠j→w∈N i→w∈N j→w∈S) :
    ∃B:Finset W,∀i,(N i∩B).card=k i := by
  have each : ∀i,∃U:Finset W,U⊆N i \ S ∧ U.card=k i-(N i∩P).card := by
    intro i
    have h : k i-(N i∩P).card≤(N i \ S).card := by have := l i;omega
    have z : 0<(powersetCard (k i-(N i∩P).card) (N i \ S)).card := by
      rw [card_powersetCard]; exact Nat.choose_pos h
    obtain ⟨u,q⟩ := card_pos.mp z
    exact ⟨u,mem_powersetCard.mp q⟩
  choose U hu size using each
  refine ⟨P∪univ.biUnion U,?_⟩
  intro i
  have e : N i∩(P∪univ.biUnion U)=(N i∩P)∪U i := by
    ext w
    simp only [mem_inter,mem_union,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨b,h|⟨v,g⟩⟩
      · exact Or.inl ⟨b,h⟩
      · by_cases q : i=v
        · subst v; exact Or.inr g
        · obtain ⟨p,r⟩ := mem_sdiff.mp (hu v g)
          exact (r (c i v w q b p)).elim
    · rintro (⟨b,h⟩|g)
      · exact ⟨b,Or.inl h⟩
      · exact ⟨(mem_sdiff.mp (hu i g)).1,Or.inr ⟨i,g⟩⟩
  have d : Disjoint (N i∩P) (U i) := by
    apply disjoint_left.mpr
    intro w m u
    exact (mem_sdiff.mp (hu i u)).2 (j (mem_inter.mp m).2)
  rw [e,card_union_of_disjoint d,size,Nat.add_sub_of_le (a i)]

theorem balanced (N : V→Finset W) (P : Finset W) (k : V→ℕ)
    (a : ∀i,(N i).card=2*k i) (h : ∀i,(N i∩P).card≤k i)
    (c : ∀i j w,i≠j→w∈N i→w∈N j→w∈P) :
    ∃B:Finset W,∀i,(N i∩B).card=k i := by
  apply completion N P P k (Subset.refl _) h _ c
  intro i
  rw [card_inter_add_card_sdiff,a]
  omega

theorem exterior (S B : Finset W) (n : ℕ) (a : S.card=2*n) (h : (S∩B).card=n) :
    (∑w∈S,(if w∈B then (1:ℝ) else -1))=0 := by
  have e := filter_card_add_filter_neg_card_eq_card (s:=S) (fun w=>w∈B)
  rw [filter_mem_eq_inter,h,a] at e
  rw [two_mul] at e
  have q := Nat.add_left_cancel e
  rw [sum_ite,filter_mem_eq_inter,sum_const,sum_const,h,q]
  simp

-- The exterior-only constant can be omitted before taking ratios;
-- the source sum is the term isolated by Condition103.effective_energy.
theorem portEnergy (N : V→Finset W) (B : Finset W)
    (a : ∀i,(N i).card=2*(N i∩B).card) (K P : ℝ) (σ : V→ℝ) :
    K*(P+∑i,σ i*(∑w∈N i,(if w∈B then (1:ℝ) else -1)))=K*P := by
  have h := fun i=>exterior (N i) B _ (a i) rfl
  simp only [h,mul_zero,sum_const_zero,add_zero]

#print axioms completion
#print axioms balanced
#print axioms exterior
#print axioms portEnergy
end Lattice220
