import WallGas130
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Linarith

namespace DiskGas130
open scoped BigOperators
open WallGas130
noncomputable section
variable {B F : Type} [DecidableEq B] [NormedField F]
variable (G : Grid B) (w : B → F) (M : ℝ)

-- The exponent counts every deleted site, including the anchor.
def Budget := ∀ (u : Finset B) (a : B), a ∈ u →
    ∑ p : G.Rooted u a, ‖∏ x ∈ p.val.val,w x‖ * M^(u.card-(G.far u p.val.val).card) ≤ M-1

theorem one_step (hM : 1≤M) (budget : Budget G w M)
    (u : Finset B) (a : B) (ha : a∈u)
    (inner : ∀ v⊆u.erase a, ‖G.Z w v‖≤M^((u.erase a).card-v.card)*‖G.Z w (u.erase a)‖) :
    ‖G.Z w (u.erase a)‖≤M*‖G.Z w u‖ ∧
    M*‖G.Z w u-G.Z w (u.erase a)‖≤(M-1)*‖G.Z w (u.erase a)‖ := by
  classical
  let D := G.Z w (u.erase a)
  let W := G.Z w u
  have hm : 0≤M := by linarith
  have rec : W-D=∑ p : G.Rooted u a, (∏ x ∈ p.val.val,w x)*G.Z w (G.far u p.val.val) := by
    dsimp [W,D]
    rw [G.recurrence w u a,add_sub_cancel_left]
  have bound : M*‖W-D‖≤(M-1)*‖D‖ := by
    rw [rec]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hm).trans ?_
    rw [Finset.mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_right (budget u a ha) (norm_nonneg D))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    let f := G.far u p.val.val
    have sub : f⊆u.erase a := by
      intro x hx
      obtain ⟨hu,hn⟩ := (G.in_far).1 hx
      exact Finset.mem_erase.mpr ⟨fun e => hn a p.property.1 (Or.inl e.symm),hu⟩
    have inc : u.card-f.card=((u.erase a).card-f.card)+1 := by
      have h := Finset.card_le_card sub
      have h' := Finset.card_lt_card (Finset.erase_ssubset ha)
      rw [Finset.card_erase_of_mem ha] at *
      omega
    change M*‖(∏ x ∈ p.val.val,w x)*G.Z w f‖≤
      ‖∏ x ∈ p.val.val,w x‖ * M^(u.card-f.card)*‖D‖
    rw [norm_mul,inc,pow_succ]
    calc
      _ ≤ M*(‖∏ x ∈ p.val.val,w x‖*(M^((u.erase a).card-f.card)*‖D‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inner f sub) (norm_nonneg _)) hm
      _ = _ := by ring
  have tri : ‖D‖≤‖W‖+‖W-D‖ := by
    have h := norm_sub_le W (W-D)
    rwa [sub_sub_cancel] at h
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left tri hm],bound⟩

theorem nested (hM : 1≤M) (budget : Budget G w M) (u : Finset B) :
    ∀ v⊆u, ‖G.Z w v‖≤M^(u.card-v.card)*‖G.Z w u‖ := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    intro v sub
    by_cases h : v=u
    · subst v; simp
    obtain ⟨a,ha,ins⟩ := Finset.ssubset_iff_exists_subset_erase.mp (sub.ssubset_of_ne h)
    have inner := ih (u.erase a) (Finset.erase_ssubset ha)
    have step := (one_step G w M hM budget u a ha inner).1
    have inc : u.card-v.card=((u.erase a).card-v.card)+1 := by
      have hv := Finset.card_le_card ins
      have hc := Finset.card_lt_card (Finset.erase_ssubset ha)
      rw [Finset.card_erase_of_mem ha] at *
      omega
    refine (inner v ins).trans ?_
    rw [inc,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left step (pow_nonneg (by linarith) _)

theorem gas_empty : G.Z w ∅=1 := by
  classical
  let q : G.Config ∅ := ⟨∅,Finset.Subset.rfl,by intro f _; simp⟩
  unfold Grid.Z
  rw [Finset.sum_eq_single q]
  · simp [q]
  · intro b _ h
    exact (h (Subtype.ext (Finset.Subset.antisymm b.property.1 (Finset.empty_subset _)))).elim
  · simp

theorem zero_free (hM : 1≤M) (budget : Budget G w M) (u : Finset B) : G.Z w u≠0 := by
  intro zero
  have h := nested G w M hM budget u ∅ (Finset.empty_subset _)
  simp [gas_empty G w,zero] at h
  linarith

end
end DiskGas130
