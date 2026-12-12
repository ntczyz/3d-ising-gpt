import Fold161Affine
open Finset Tile148 Classical Fold160
open scoped BigOperators symmDiff
noncomputable section
namespace Fold161
variable {n : ℕ} {p : ArrayC (n+1)} {S T : Finset (Key n)}

theorem toClosed (a : S ∈ choices p) (b : T ∈ choices p) :
    S ∆ T ∈ closed (flexible p) := by
  obtain ⟨i,j⟩ := (mem_filter.mp a).2
  obtain ⟨k,l⟩ := (mem_filter.mp b).2
  exact mem_filter.mpr ⟨mem_powerset.mpr (differs j l),xor_even i k⟩

theorem fromClosed (a : S ∈ choices p) (b : T ∈ closed (flexible p)) :
    S ∆ T ∈ choices p := by
  obtain ⟨i,j⟩ := (mem_filter.mp a).2
  obtain ⟨k,l⟩ := mem_filter.mp b
  exact mem_filter.mpr ⟨mem_univ _,xor_even i l,toggle_ok j (mem_powerset.mp k)⟩

theorem affine_sum (a : S ∈ choices p) (f : Finset (Key n) → ℝ) :
    ∑ T ∈ choices p,f T = ∑ T ∈ closed (flexible p),f (S ∆ T) := by
  apply sum_bij' (fun U _ => S ∆ U) (fun U _ => S ∆ U)
  · exact fun _ => toClosed a
  · exact fun _ => fromClosed a
  all_goals intros; simp

theorem affine_count (a : S ∈ choices p) :
    (choices p).card * (2:ℝ)^Fintype.card (Node n) =
      (fixed (flexible p)).card * (2:ℝ)^(flexible p).card := by
  have h := affine_sum a (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [h,count]

theorem trim (p : ArrayC (n+1)) :
    Z p = ∑ T ∈ choices p,(2:ℝ)^Fintype.card (Node n) * Z (adjust p T) := by
  rw [one,←sum_filter]
  symm
  refine sum_subset (fun t h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩) ?_
  intro t h z
  have g : ¬viable p t := fun w =>
    z (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,w⟩)
  unfold viable at g
  push_neg at g
  obtain ⟨e,q⟩ := g
  rw [dead _ e q,mul_zero]

theorem cycles (a : S ∈ choices p) :
    Z p = ∑ T ∈ closed (flexible p),(2:ℝ)^Fintype.card (Node n) * Z (adjust p (S ∆ T)) := by
  rw [trim,affine_sum a]

theorem none_left (h : choices p=∅) : Z p=0 := by rw [trim,h,sum_empty]

#print axioms affine_sum
#print axioms affine_count
#print axioms cycles
#print axioms none_left
end Fold161
