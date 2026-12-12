import Fold163Mass
open Finset Tile148 Classical Fold160 Fold161 Fold162
open scoped BigOperators
noncomputable section
namespace Fold163
variable {n : ℕ}

def good (p : ArrayC (n+1)) := (closed univ).filter (fun S => passes (adjust p S))

theorem by_good {p : ArrayC (n+1)} (h : positive p) :
    Z p = ∑ S ∈ good p,(2:ℝ)^Fintype.card (Node n) * Z (adjust p S) := by
  rw [one,←sum_filter]
  symm
  unfold good closed
  rw [powerset_univ]
  apply sum_subset (filter_subset _ _)
  intro S i j
  have m := nn_adjust h S
  have k : ¬0<Z (adjust p S) := fun k => j (mem_filter.mpr ⟨i,(precisely m).mpr k⟩)
  rw [le_antisymm (not_lt.mp k) (Z_nonneg m),mul_zero]

theorem equal_mass {p : ArrayC (n+1)} (h : positive p) (u : allFlat p)
    {S : Finset (Key n)} (j : S ∈ good p) :
    scale p * Z (adjust p S) = (fixed (nextBoth p)).card * M p := by
  have g := (mem_filter.mp j).2
  rw [flat_value (adjust_flat u S) g,next_eq h g.1,mul_left_comm,mass_balance u g.1]

theorem mass_pos {p : ArrayC n} (h : positive p) (v : intact p) : 0 < M p := by
  apply prod_pos
  intro e _
  exact lt_of_le_of_ne (add_nonneg (h e).1 (h e).2)
    (fun z => v e (Prod.ext ((add_zero (h e).1 (h e).2).mp z.symm).1
        ((add_zero (h e).1 (h e).2).mp z.symm).2))

theorem flat_count {p : ArrayC (n+1)} (h : positive p) (u : allFlat p) (a : passes p) :
    (good p).card * (2:ℝ)^Fintype.card (Node n) * (fixed (nextBoth p)).card =
      scale p * (fixed (both p)).card := by
  apply mul_right_cancel₀ (mass_pos h a.1).ne'
  have l := congrArg (fun y => scale p * y) (by_good h)
  change scale p * Z p = scale p * _ at l
  rw [flat_value u a,mul_sum] at l
  rw [sum_congr rfl (g:=fun _ => (2:ℝ)^Fintype.card (Node n) *
    ((fixed (nextBoth p)).card * M p)) (fun S j => by
      rw [mul_left_comm, equal_mass h u j]),sum_const,nsmul_eq_mul] at l
  simpa only [mul_assoc] using l.symm

#print axioms by_good
#print axioms equal_mass
#print axioms flat_count
end Fold163
