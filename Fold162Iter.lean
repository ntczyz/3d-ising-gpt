import Fold162Preserve
open Finset Tile148 Classical Fold160 Fold161
open scoped BigOperators
noncomputable section
namespace Fold162
variable {n : ℕ}

def survivors (p : ArrayC (n+1)) := (support (merge p)).powerset.filter
  (fun S => passes (adjust (merge p) (complete S)))

theorem survives {p : ArrayC (n+1)} (h : positive p) (S : Finset (Key n)) :
    S∈survivors p ↔ S∈(support (merge p)).powerset ∧ 0 < Z (adjust (merge p) (complete S)) := by
  rw [survivors,mem_filter,precisely (nn_adjust (nn_merge h) _)]

theorem step {p : ArrayC (n+1)} (h : positive p) :
    Z p = ∑ S ∈ survivors p, (2:ℝ)^Fintype.card (Node n) * Z (adjust (merge p) (complete S)) := by
  rw [merged p,branch]
  symm
  apply sum_subset (filter_subset _ _)
  intro S i j
  have u : ¬0 < Z (adjust (merge p) (complete S)) :=
    fun t => j ((survives h S).mpr ⟨i,t⟩)
  rw [le_antisymm (not_lt.mp u) (Z_nonneg (nn_adjust (nn_merge h) _)),mul_zero]

def solvePos : (m : ℕ) → ArrayC m → ℝ
  | 0,p => Z p
  | m+1,p => ∑ S ∈ survivors p,(2:ℝ)^Fintype.card (Node m) *
    solvePos m (adjust (merge p) (complete S))

theorem full {n : ℕ} {p : ArrayC n} (h : positive p) : solvePos n p = Z p := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [solvePos,step h]
    exact sum_congr rfl (fun S _ => congrArg _ (ih (nn_adjust (nn_merge h) (complete S))))

theorem real_boxes {a b c p q r : ℕ} (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) {K : ℝ}
    (k : 0≤K) :
    solvePos (p+(q+r)) (Fold160.init ha hb hc K) =
      (2:ℝ)^(2^(p+(q+r))-a*(b*c)) * boxZ a b c K := by
  rw [full (physical_nn ha hb hc k),←exact_all,all_boxes]

#print axioms survives
#print axioms full
#print axioms real_boxes
end Fold162
