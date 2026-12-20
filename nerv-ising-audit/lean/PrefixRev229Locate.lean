import PrefixRev229Sandwich

open Cubic Real Filter Topology Set ColumnAudit
noncomputable section
namespace Rev229

def firstAt (s : ℕ → ℝ) (x : ℝ) : ℕ := by
  classical
  exact if t : ∃ n, s n ≤ x then Nat.find t else 0

def bracket (s : ℕ → ℝ) (x : ℝ) := firstAt s x - 1

variable {s : ℕ → ℝ}

theorem crossed (h : Tendsto s atTop (𝓝 0)) {x : ℝ} (p : 0 < x) :
    s (firstAt s x) ≤ x ∧ ∀ j, j < firstAt s x → x < s j := by
  classical
  have t : ∃ n, s n ≤ x :=
    ((h.eventually (gt_mem_nhds p)).mono (fun _ a => le_of_lt a)).exists
  rw [firstAt,dif_pos t]
  exact ⟨Nat.find_spec t,fun j hj => lt_of_not_ge (Nat.find_min t hj)⟩

theorem firstAtLimit (hs : ∀ j, 0 < s j) (h : Tendsto s atTop (𝓝 0)) :
    Tendsto (firstAt s) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr (fun b => ?_)
  induction b with
  | zero => exact Eventually.of_forall (fun _ => Nat.zero_le _)
  | succ b ih =>
    filter_upwards [ih,Ioo_mem_nhdsGT (hs b)] with x hb hx
    have w := (crossed h hx.1).1
    have e : firstAt s x ≠ b := fun e => hx.2.not_ge (e ▸ w)
    omega

theorem bracketLimit (hs : ∀ j, 0 < s j) (h : Tendsto s atTop (𝓝 0)) :
    Tendsto (bracket s) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr (fun b => ?_)
  filter_upwards [(firstAtLimit hs h).eventually (eventually_ge_atTop (b+1))] with x hx
  unfold bracket
  omega

theorem bracketEvent (hs : ∀ j, 0 < s j) (h : Tendsto s atTop (𝓝 0)) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), s (bracket s x + 1) ≤ x ∧ x ≤ s (bracket s x) := by
  filter_upwards [self_mem_nhdsWithin,(firstAtLimit hs h).eventually (eventually_ge_atTop 1)]
    with x hx hp
  have w : bracket s x + 1 = firstAt s x := by unfold bracket; omega
  exact ⟨by rw [w]; exact (crossed h hx).1,((crossed h hx).2 _ (by omega)).le⟩

theorem increasingMag {K : ℝ} (hK : 0 ≤ K) : Monotone (rightMag K) := by
  intro a b hab
  rw [rightMag,rightMag,← derivWithin_Ioi_eq_Ici,← derivWithin_Ioi_eq_Ici]
  exact (field_convex hK).monotoneOn_rightDeriv (by simp) (by simp) hab

#print axioms crossed
#print axioms firstAtLimit
#print axioms bracketLimit
#print axioms bracketEvent
#print axioms increasingMag

end Rev229
