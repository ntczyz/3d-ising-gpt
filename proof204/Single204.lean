import Slice204

namespace Rim204
open Finset
open scoped BigOperators Classical
noncomputable section
variable {L b c r k : ℕ}

lemma deficit_gap (hk : k < r) : (2*r-2)*(2*r) < 4*(r^2-k) := by
  have a := Nat.le_self_pow (by decide : 2 ≠ 0) r
  have h1 : 2*r-2+2 = 2*r := by omega
  have h2 : r^2-k+k = r^2 := by omega
  nlinarith [congrArg (fun x => x*(2*r)) h1]

/-- All configurations in the first r places have exactly one nonempty
    plane. This does not require an assumption of connectivity. -/
theorem unique_slice {S : Box L b c} (hk : k < r)
    (ha : longitudinal S = r^2-k) (hb : transverse S = 2*r) :
    ∃ i T, T.Nonempty ∧ S = spike i T := by
  by_contra! no
  have cap (i) : boundary (S i) ≤ 2*r-2 := by
    by_cases hi : (S i).Nonempty
    · have next : ∃ j, j ≠ i ∧ (S j).Nonempty := by
        by_contra! bad
        apply no i _ hi
        funext j
        by_cases e : j = i
        · simp [e]
        · rw [spike,if_neg e]
          exact not_nonempty_iff_eq_empty.mp (bad j e)
      obtain ⟨j,ne,hj⟩ := next
      have sub : ({i,j} : Finset (Fin L)) ⊆ univ := subset_univ _
      have h := sum_le_sum_of_subset_of_nonneg (f := fun u => boundary (S u)) sub
        (by intros; exact Nat.zero_le _)
      rw [sum_pair (Ne.symm ne)] at h
      change boundary (S i) + boundary (S j) ≤ transverse S at h
      rw [hb] at h
      have := at_least_two hj
      omega
    · simp [not_nonempty_iff_eq_empty.mp hi]
  have exc := slice_cap S _ cap
  rw [ha,hb] at exc
  exact (deficit_gap hk).not_le exc

/-- Exact multiplicity of a one-plane shape in a box. -/
theorem sum_slice {F : Type*} [AddCommMonoid F] (g : Box L b c → F)
    (hs : ∀ S, g S ≠ 0 → ∃ i T, T.Nonempty ∧ S = spike i T) :
    ∑ S, g S = ∑ i : Fin L, ∑ T : Plane b c, g (spike i T) := by
  have inner (S : Box L b c) :
      g S = ∑ i : Fin L, ∑ T : Plane b c, if S = spike i T then g S else 0 := by
    by_cases zero : g S = 0
    · simp [zero]
    obtain ⟨i,U,hu,eq⟩ := hs S zero
    have inj (j : Fin L) (T : Plane b c) (e : S = spike j T) : i=j ∧ U=T := by
      have p := congrFun (eq.symm.trans e) i
      rw [spike_self] at p
      by_cases h : i=j
      · rw [←h,spike_self] at p
        exact ⟨h,p⟩
      · rw [spike,if_neg h] at p
        exact False.elim (hu.ne_empty p)
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [sum_eq_single_of_mem U (mem_univ _)]
      · rw [if_pos eq]
      · intro T _ ne
        exact if_neg (fun e => ne (inj i T e).2.symm)
    · intro j _ ne
      exact sum_eq_zero (fun T _ => if_neg (fun e => ne (inj j T e).1.symm))
  calc
    _ = ∑ S : Box L b c, ∑ i : Fin L, ∑ T : Plane b c,
        if S = spike i T then g S else 0 := sum_congr rfl (fun S _ => inner S)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp

#print axioms deficit_gap
#print axioms unique_slice
#print axioms sum_slice
end
end Rim204
