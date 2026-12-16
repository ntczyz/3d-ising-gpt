import LogBase207
namespace Joint207
open Finset
open scoped BigOperators
noncomputable section

variable {E I J : Type} [Field E] [CharZero E] [Fintype I] [Fintype J]
namespace Steps
variable {P : Primitives E J} (U : Steps P I)

/-- Normalize one top coefficient and differentiate. The derivative
    relation keeps the same degree but one fewer allowed top entry. -/
theorem eliminate (n : ℕ) : ∀ c : I → E, (∀ i, c i ∈ P.K) →
    U.atMost c n → U.eval c = 0 → ∀ i, c i = 0 := by
  classical
  induction n with
  | zero =>
    intro c _ hb hv i
    obtain ⟨o,ho,only⟩ := U.base
    have other (j : I) (hne : j ≠ o) : c j = 0 := by
      apply hb
      by_contra! h
      exact hne (only _ (by omega))
    by_cases hi : i = o
    · subst i
      unfold eval at hv
      rw [sum_eq_single o] at hv
      · rwa [ho,mul_one] at hv
      · intro j _ hj
        rw [other j hj,zero_mul]
      · simp
    · exact other i hi
  | succ n ih =>
    suffices aux : ∀ m, ∀ s : Finset I, s.card = m → ∀ c : I → E,
        (∀ i, c i ∈ P.K) → U.atMost c (n+1) → U.eval c = 0 →
        (∀ i, U.deg i = n+1 → c i ≠ 0 → i ∈ s) → ∀ i, c i = 0 by
      intro c h hc hz
      exact aux _ univ rfl c h hc hz (fun _ _ _ => mem_univ _)
    intro m
    induction m using Nat.strong_induction_on with
    | h m lower =>
      intro s hs c h hc hz hsup
      by_cases ex : ∃ i, U.deg i = n+1 ∧ c i ≠ 0
      · obtain ⟨i,hi,hne⟩ := ex
        have his := hsup i hi hne
        let a := fun t => (c i)⁻¹ * c t
        have ha (t) : a t ∈ P.K := P.K.mul_mem (P.K.inv_mem (h i)) (h t)
        have hab : U.atMost a (n+1) := by
          intro j hj
          simp only [a,hc j hj,mul_zero]
        have hae : U.eval a = 0 := by
          have he : U.eval a = (c i)⁻¹ * U.eval c := by
            simp only [eval,a,mul_sum,mul_assoc]
          rw [he,hz,mul_zero]
        have ai : a i = 1 := inv_mul_cancel hne
        have hz' : U.eval (U.diff a) = 0 := by
          rw [←U.chain_rule,hae,map_zero]
        have keep (j : I) (hj : U.deg j = n+1) (hh : U.diff a j ≠ 0) : j ∈ s.erase i := by
          rw [U.top hab hj.ge] at hh
          refine mem_erase.mpr ⟨?_,hsup j hj ?_⟩
          · intro he
            rw [he,ai,P.f.d_one] at hh
            exact hh rfl
          · intro he
            have he' : a j = 0 := by simp [a,he]
            rw [he',map_zero] at hh
            exact hh rfl
        have lt : (s.erase i).card < m := by
          rw [←hs]
          exact card_erase_lt_of_mem his
        have all := lower _ lt _ rfl _ (U.closed ha) (U.bound hab) hz' keep
        have bad := U.rigid ha hab all i hi (by omega)
        exact False.elim (one_ne_zero (ai.symm.trans bad))
      · apply ih c h _ hz
        intro i hi
        by_cases he : U.deg i = n+1
        · by_contra hne
          exact ex ⟨i,he,hne⟩
        · exact hc i (by omega)

theorem free : LinearIndependent P.K U.v := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let m := ∑ j, U.deg j
  have b : U.atMost (fun j => (c j : E)) m := by
    intro j hj
    have he : U.deg j ≤ m := single_le_sum (fun k _ => Nat.zero_le (U.deg k)) (mem_univ _)
    omega
  have e : U.eval (fun j => (c j : E)) = 0 := by
    exact h
  exact Subtype.ext (U.eliminate m _ (fun i => (c i).property) b e i)

#print axioms eliminate
#print axioms free
end Steps
end
end Joint207
