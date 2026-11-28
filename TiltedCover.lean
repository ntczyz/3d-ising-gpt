import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TiltedCover
open scoped BigOperators
variable {V E : Type*}

-- A one-bit potential specifies which copy is named first at a vertex.
def fits (u v : E → V) (F : Finset E) (tw : E → Bool) (s : V → Bool) : Prop :=
  ∀ e ∈ F, xor (s (u e)) (s (v e)) = tw e

def flip (g : V → Bool) : Equiv.Perm (V → Bool) where
  toFun s := fun i => xor (s i) (g i)
  invFun s := fun i => xor (s i) (g i)
  left_inv s := by funext i; change xor (xor (s i) (g i)) (g i) = s i; cases s i <;> cases g i <;> rfl
  right_inv s := by funext i; change xor (xor (s i) (g i)) (g i) = s i; cases s i <;> cases g i <;> rfl

private theorem xor_cancel (a b c d : Bool) :
    (xor (xor a c) (xor b d) = false) ↔ (xor a b = xor c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem rename (u v : E → V) (F : Finset E) (tw : E → Bool) (g s : V → Bool)
    (hg : fits u v F tw g) :
    fits u v F (fun _ => false) (flip g s) ↔ fits u v F tw s := by
  unfold fits
  constructor <;> intro h e he
  · rw [← hg e he]; exact (xor_cancel ..).mp (h e he)
  · apply (xor_cancel ..).mpr; rw [hg e he]; exact h e he

variable [Fintype V] [DecidableEq V]
noncomputable def count (u v : E → V) (F : Finset E) (tw : E → Bool) : ℝ := by
  classical exact ∑ s : V → Bool, if fits u v F tw s then 1 else 0

theorem balanced (u v : E → V) (F : Finset E) (tw : E → Bool)
    (g : V → Bool) (hg : fits u v F tw g) :
    count u v F tw = count u v F (fun _ => false) := by
  classical
  unfold count
  calc
    _ = ∑ s : V → Bool, if fits u v F (fun _ => false) (flip g s) then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro s _; rw [rename u v F tw g s hg]
    _ = _ := Equiv.sum_comp (flip g) (fun s => if fits u v F (fun _ => false) s then (1:ℝ) else 0)

-- Each selected FK bond e contributes its physical weight exp(4K_e)-1.
-- This formula also permits arbitrary nonuniform or formal real weights.
variable [Fintype E] [DecidableEq E]
noncomputable def expansion (u v : E → V) (w : E → ℝ) (tw : E → Bool) :=
  ∑ F : Finset E, (∏ e ∈ F, w e) * count u v F tw

noncomputable def localPartition (u v : E → V) (w : E → ℝ) (tw : E → Bool) :=
  ∑ s : V → Bool, ∏ e, ((if xor (s (u e)) (s (v e)) = tw e then w e else 0) + 1)

theorem bond_expansion (u v : E → V) (w : E → ℝ) (tw : E → Bool) :
    localPartition u v w tw = expansion u v w tw := by
  classical
  unfold localPartition expansion count
  calc
    _ = ∑ s : V → Bool, ∑ F : Finset E, (∏ e ∈ F, w e) *
          (if fits u v F tw s then 1 else 0) := by
      apply Finset.sum_congr rfl; intro s _
      rw [Fintype.prod_add]
      apply Finset.sum_congr rfl; intro F _
      simp only [Finset.prod_const_one,mul_one]
      by_cases h : fits u v F tw s
      · rw [if_pos h,mul_one]
        apply Finset.prod_congr rfl; intro e he; rw [if_pos (h e he)]
      · rw [if_neg h,mul_zero]
        unfold fits at h
        push_neg at h
        obtain ⟨e,he,ht⟩ := h
        exact Finset.prod_eq_zero he (if_neg ht)
    _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]

open Classical in
theorem obstruction_sum (u v : E → V) (w : E → ℝ) (tw : E → Bool) :
    expansion u v w (fun _ => false) - expansion u v w tw =
      ∑ F : Finset E, (if ∃ g, fits u v F tw g then 0
        else (∏ e ∈ F, w e) * count u v F (fun _ => false)) := by
  classical
  unfold expansion
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro F _
  split_ifs with h
  · obtain ⟨g,hg⟩ := h; rw [balanced u v F tw g hg,sub_self]
  · have hn : count u v F tw = 0 := by
      unfold count
      apply Finset.sum_eq_zero; intro s _
      exact if_neg (fun hs => h ⟨s,hs⟩)
    simp [hn]

theorem twist_le (u v : E → V) (w : E → ℝ) (tw : E → Bool)
    (ferro : ∀ e, 0 ≤ w e) :
    localPartition u v w tw ≤ localPartition u v w (fun _ => false) := by
  classical
  rw [bond_expansion,bond_expansion]
  apply sub_nonneg.mp
  rw [obstruction_sum]
  apply Finset.sum_nonneg
  intro F _
  split_ifs
  · exact le_rfl
  · apply mul_nonneg (Finset.prod_nonneg (fun e _ => ferro e))
    unfold count
    apply Finset.sum_nonneg
    intro s _
    split_ifs <;> norm_num

-- One selected edge in the two-sheet lift (spins written as a and a*r).
def sign (r : Bool) : ℝ := if r then -1 else 1
theorem two_sheet_edge (a b : ℝ) (r t crossed : Bool) :
    (if crossed then a*(b*sign t)+(a*sign r)*b
      else a*b+(a*sign r)*(b*sign t)) =
    if r=t then 2*a*b*(if r && crossed then -1 else 1) else 0 := by
  cases r <;> cases t <;> cases crossed <;> simp [sign] <;> ring

-- Reversing two fixed bottom spins inserts two local factors. Translation
-- invariance makes all single-insertion contributions equal, at every K.
variable {S : Type*} [Fintype S]
noncomputable def pairMoment (p f g : S → ℝ) : ℝ := ∑ t, p t * f t * g t
noncomputable def covariance (p f g : S → ℝ) : ℝ :=
  pairMoment p f g - (∑ t, p t * f t)*(∑ t, p t * g t)
theorem pair_difference (p a b c : S → ℝ)
    (translate : (∑ t, p t * a t) = (∑ t, p t * c t)) :
    pairMoment p c b - pairMoment p a b = covariance p c b - covariance p a b := by
  unfold covariance
  rw [translate]
  ring

-- Consecutive layers may use different reflections. A constant free
-- end vector propagates the symmetry to any finite number of transfers.
noncomputable def row (C : S → S → ℝ) : ℕ → S → ℝ
  | 0, _ => 1
  | n+1, s => ∑ t, C s t * row C n t
theorem reflected_rows (C : S → S → ℝ) (r : ℕ → Equiv.Perm S)
    (bonds : ∀ j s t, C (r j s) (r (j+1) t) = C s t) (n j : ℕ) (s : S) :
    row C n (r j s) = row C n s := by
  induction n generalizing j s with
  | zero => rfl
  | succ n ih =>
    change (∑ t, C (r j s) t * row C n t) = ∑ t, C s t * row C n t
    rw [← Equiv.sum_comp (r (j+1)) (fun t => C (r j s) t * row C n t)]
    apply Finset.sum_congr rfl
    intro t _
    rw [bonds, ih (j+1) t]

-- A lifted closed path on a tilted torus with zero longitudinal winding
-- has dx+dy+dz=0. Crossing the x seam with odd winding costs ≥2L steps.
theorem tilted_length (dx dy dz len L : ℤ) (level : dx+dy+dz=0)
    (wind : L ≤ |dx|) (steps : |dx|+|dy|+|dz| ≤ len) : 2*L ≤ len := by
  have h : |dx| ≤ |dy|+|dz| := by
    have h' : dx = -(dy+dz) := by linarith
    rw [h',abs_neg]; exact abs_add _ _
  linarith

#print axioms obstruction_sum
#print axioms twist_le
#print axioms bond_expansion
#print axioms tilted_length
end TiltedCover
