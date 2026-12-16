import Count206
import Mathlib.Data.ZMod.Basic

namespace Cubic206
open Finset
open scoped BigOperators
noncomputable section
variable {K R : Type} [Field K] [Field R] [Algebra K R]

theorem binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h := x.val_lt
  by_cases e : x.val = 0
  · exact Or.inl (ZMod.val_injective 2 (show x.val = (0:ZMod 2).val by rw [e]; rfl))
  · right
    apply ZMod.val_injective 2
    rw [ZMod.val_one]
    omega

namespace Tower
variable (T : Tower K R)

theorem pole_sum {s : Finset ℕ} {b : ℕ} (h : ∀ i ∈ s, i ≤ b) :
    ∑ i ∈ s, T.y^i ∈ (T.P 0).A ∧ (T.P 0).p (∑ i ∈ s, T.y^i) ≤ b := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,(T.P 0).zero]
    exact ⟨(T.P 0).A.zero_mem,Nat.zero_le _⟩
  | @insert i s hi ih =>
    obtain ⟨ha,hb⟩ := ih (fun k hk => h k (mem_insert_of_mem hk))
    have hx := (T.P 0).A.pow_mem (T.yA 0) i
    rw [sum_insert hi]
    refine ⟨(T.P 0).A.add_mem hx ha,((T.P 0).add hx ha).trans (max_le ?_ hb)⟩
    rw [(T.P 0).power (T.yA 0) T.y0,T.yp,show D 0 = 1 by rfl,mul_one]
    exact h i (mem_insert_self _ _)

theorem nonzero_sum {s : Finset ℕ} (h : s.Nonempty) :
    (∑ i ∈ s, T.t^i) ≠ 0 := by
  intro e
  let m := s.max' h
  have hm : m ∈ s := s.max'_mem h
  have le (i) (hi : i ∈ s.erase m) : i < m :=
    lt_of_le_of_ne (s.le_max' i (mem_erase.mp hi).2) (mem_erase.mp hi).1
  have he : (∑ i ∈ s.erase m, T.y^i) + T.y^m = 0 := by
    rw [sum_erase_add _ _ hm]
    simpa only [y,map_sum,map_pow,map_zero] using congrArg (algebraMap K R) e
  have hn : -T.y^m = T.y^m := neg_eq_of_add_eq_zero_left (T.char2 _)
  rw [add_eq_zero_iff_eq_neg,hn] at he
  by_cases em : m = 0
  · have emp : s.erase m = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro i hi
      have := le i hi
      omega
    rw [emp,sum_empty,em,pow_zero] at he
    exact zero_ne_one he
  have hs := (T.pole_sum (s := s.erase m) (b := m-1)
    (fun i hi => Nat.le_sub_one_of_lt (le i hi))).2
  rw [he,y,(T.P 0).power (T.yA 0) T.y0,T.yp,show D 0 = 1 by rfl,mul_one] at hs
  omega

theorem powers_free [Algebra (ZMod 2) K] :
    LinearIndependent (ZMod 2) (fun j : ℕ => T.t^j) := by
  rw [linearIndependent_iff']
  intro s g h i hi
  by_contra he
  let f := s.filter (fun k => g k ≠ 0)
  have hf : f.Nonempty := ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  apply T.nonzero_sum hf
  calc
    _ = ∑ k ∈ f, g k • T.t^k := by
      apply sum_congr rfl
      intro k hk
      have one := (binary (g k)).resolve_left (mem_filter.mp hk).2
      rw [one,one_smul]
    _ = ∑ k ∈ s, g k • T.t^k := by
      apply sum_subset (filter_subset _ s)
      intro k hk hnk
      have hg : g k = 0 := by
        by_contra nz
        exact hnk (mem_filter.mpr ⟨hk,nz⟩)
      rw [hg,zero_smul]
    _ = 0 := h
end Tower

/-- The only substantive remaining inputs are the tower and the Taylor
    identities. The binary constants and powers of the coordinate have
    been discharged. -/
theorem sharp_binary [Algebra (ZMod 2) K] [Algebra (ZMod 2) R]
    [IsScalarTower (ZMod 2) K R] (T : Tower K R) (L : Link T) (m : ℕ) :
    dim (ZMod 2) L.z L.g m ≤ (m+2)^3 ∧
      (22500 ≤ m → 4*m^3 < 45000^3 * dim (ZMod 2) L.z L.g m) :=
  L.cubic binary T.powers_free m

#print axioms binary
#print axioms Tower.nonzero_sum
#print axioms Tower.powers_free
#print axioms sharp_binary
end
end Cubic206
