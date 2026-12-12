import Fold161Orient
open Finset Tile148 Classical Fold160
open scoped BigOperators
noncomputable section
namespace Fold161
variable {n : ℕ}

theorem merged (p : ArrayC n) : Z p=Z (merge p) := by simp only [Z,direction]

def solveEdge : (m : ℕ) → ArrayC m → ℝ
  | 0,p => Z p
  | m+1,p => ∑ S ∈ (support (merge p)).powerset,(2:ℝ)^Fintype.card (Node m) *
    solveEdge m (adjust (merge p) (complete S))

theorem edge_all (n : ℕ) (p : ArrayC n) : solveEdge n p=Z p := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [solveEdge,merged p,branch]
    simp only [ih]

theorem boxes {a b c p q r : ℕ} (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) (K : ℝ) :
    solveEdge (p+(q+r)) (Fold160.init ha hb hc K) =
      (2:ℝ)^(2^(p+(q+r))-a*(b*c)) * boxZ a b c K := by
  rw [edge_all,←exact_all,all_boxes]

#print axioms edge_all
#print axioms boxes
end Fold161
