import Fold163Mask
open Finset Tile148 Classical Fold160 Fold161 Fold162
open scoped BigOperators
noncomputable section
namespace Fold163
variable {n : ℕ}

theorem some_good {p : ArrayC (n+1)} (h : positive p) (a : passes p) :
    (good p).Nonempty := by
  by_contra v
  have z := (precisely h).mp a
  rw [by_good h,not_nonempty_iff_eq_empty.mp v,sum_empty] at z
  exact lt_irrefl _ z

theorem shape {p q : ArrayC n} (g : both p=both q) (e : Key n) :
    rich (p e) ↔ rich (q e) := by
  have d : e ∈ both p ↔ e ∈ both q := by rw [g]
  simpa only [both,mem_filter,mem_univ,true_and,rich] using d

theorem same_scale {p q : ArrayC (n+1)} (g : both p=both q) : scale p=scale q := by
  apply prod_congr rfl
  intro e _
  simp only [copies,lower,shape g]

theorem through_rich {p : ArrayC (n+1)} (h : positive p) (a : passes p) (v : Node n) :
    rich (through p (v,none)) ↔ rich (seam p false v) ∨ rich (seam p true v) := by
  obtain ⟨S,g⟩ := some_good h a
  apply rich_mul (h _) (h _)
  intro z
  have j : through p (v,none)=(0,0) := z
  exact (mem_filter.mp g).2.1 (v,none) (by rw [resolve,j];simp [Fold160.mul])

theorem same_next {p q : ArrayC (n+1)} (h : positive p) (k : positive q)
    (a : passes p) (b : passes q) (g : both p=both q) : nextBoth p=nextBoth q := by
  ext ⟨v,_|i⟩
  · simp only [nextBoth,mem_filter,through_rich h a,through_rich k b,seam,lower,shape g]
  · simp only [nextBoth,mem_filter,through,lower,shape g]

theorem count {p : ArrayC (n+1)} (h : positive p) (a : passes p) :
    (good p).card * (2:ℝ)^Fintype.card (Node n) * (fixed (nextBoth p)).card =
      scale p * (fixed (both p)).card := by
  have b := (mask_pass (shadow_eq p)).mp a
  have g := mask_both (shadow_eq p)
  rw [mask_good h (shadow_nn p) (shadow_eq p),same_next h (shadow_nn p) a b g,same_scale g,g]
  exact flat_count (shadow_nn p) (shadow_flat p) b

theorem same_number {p q : ArrayC (n+1)} (h : positive p) (k : positive q)
    (a : passes p) (b : passes q) (g : both p=both q) : (good p).card=(good q).card := by
  have f := count h a
  rw [same_next h k a b g,same_scale g,g,←count k b] at f
  have j : 0 < (fixed (nextBoth q)).card := by
    apply card_pos.mpr
    refine ⟨fun _ => false,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rintro ⟨v,_|i⟩ _ <;> simp [Fold160.read,spin]
  have y := mul_right_cancel₀ (show ((fixed (nextBoth q)).card:ℝ) ≠ 0 by positivity) f
  exact Nat.cast_injective (R:=ℝ) (mul_right_cancel₀ (by positivity) y)

#print axioms same_next
#print axioms count
#print axioms same_number
end Fold163
