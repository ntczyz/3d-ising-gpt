import Fold164Volume
open Finset Classical Fold160 Fold161 Fold162 Fold163
open scoped BigOperators
noncomputable section
namespace Fold164
variable {n : ℕ}

def leaves : (m : ℕ) → ArrayC m → ℕ
  | 0,_ => 1
  | m+1,p => ∑ S ∈ survivors p,leaves m (child p S)

def trace : (m : ℕ) → ArrayC m → ℝ → Prop
  | 0,_,z => z=1
  | m+1,p,z => ∃ S ∈ survivors p, ∃ w,trace m (child p S) w ∧ z=saved p*w

theorem follow {p : ArrayC (n+1)} (h : positive p) (a : passes p) :
    (survivors p).Nonempty := by
  rw [←card_pos,correspond]
  exact card_pos.mpr (some_good (nn_merge h) (merged_pass h a))

theorem along {n : ℕ} {p : ArrayC n} (h : positive p) (a : passes p) : ∃ z,trace n p z := by
  induction n with
  | zero => exact ⟨1,rfl⟩
  | succ m ih =>
    obtain ⟨S,j⟩ := follow h a
    obtain ⟨w,r⟩ := ih (nn_adjust (nn_merge h) _) (mem_filter.mp (lift j)).2
    exact ⟨saved p*w,S,j,w,r,rfl⟩

theorem same_leaves {n : ℕ} {p q : ArrayC n} (h : positive p) (a : passes p)
    (g : uniform n p q) : leaves n p=leaves n q := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [uniform] at g
    obtain ⟨S,j⟩ := follow h a
    obtain ⟨T,k⟩ := card_pos.mp (show 0<(survivors q).card by rw [←g.2.1];exact card_pos.mpr ⟨S,j⟩)
    have z (U) (r : U∈survivors p) (V) (s : V∈survivors q) :
        leaves m (child p U)=leaves m (child q V) :=
      ih (nn_adjust (nn_merge h) _) (mem_filter.mp (lift r)).2 (g.2.2 U r V s)
    rw [leaves,leaves]
    rw [sum_congr rfl (g:=fun _ => leaves m (child q T)) (fun U r => z U r T k)]
    conv_rhs =>
      rw [sum_congr rfl (g:=fun _ => leaves m (child q T)) (fun V s =>
        (z S j V s).symm.trans (z S j T k))]
    rw [sum_const,sum_const,g.2.1]

theorem leaf_step {p : ArrayC (n+1)} (h : positive p) (a : passes p) {S}
    (j : S∈survivors p) : leaves (n+1) p=(survivors p).card * leaves n (child p S) := by
  have g := same_tree h h a a rfl
  rw [uniform] at g
  rw [leaves,sum_congr rfl (f:=fun T => leaves n (child p T)) (g:=fun _ => leaves n (child p S)) (fun T k =>
    same_leaves (nn_adjust (nn_merge h) _) (mem_filter.mp (lift k)).2 (g.2.2 T k S j))]
  simp

#print axioms along
#print axioms same_leaves
#print axioms leaf_step
end Fold164
