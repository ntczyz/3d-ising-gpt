import Sharp192
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Returns of the rooted self-avoiding path tree. The identification
with the leading term of the occupancy polynomial is in Matching192.md. -/
namespace Matching192
open Finset Axis192
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] (adj : V → Finset V)

def walks : (r : ℕ) → Finset V → V → ℕ
  | 0,_,_ => 1
  | m+1,D,x => ∑ y ∈ adj x \ D, ∑ i : Fin (m+1),
     walks i.val (insert x D) y * walks (m-i.val) D x
termination_by r => r
decreasing_by all_goals simp_wf <;> omega

theorem repeat_edge (m : ℕ) (D : Finset V) (x y : V) (h : y ∈ adj x \ D) :
    walks adj m D x ≤ walks adj (m+1) D x := by
  rw [walks]
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) h)
  let i : Fin (m+1) := ⟨0,Nat.succ_pos m⟩
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp [i,walks]

theorem pos (m : ℕ) (D : Finset V) (x y : V) (h : y ∈ adj x \ D) :
    0<walks adj m D x := by
  induction m with
  | zero => simp [walks]
  | succ m ih => exact ih.trans_le (repeat_edge _ _ _ _ _ h)

theorem minimum (m d : ℕ) (x y : V) (h : y ∈ adj x \ (∅:Finset V))
    (a : ℕ → ℝ) (z : ℝ) (nz : z≠0)
    (lead : a d=z*(walks adj m ∅ x:ℝ))
    (k0 : ℕ) (c : ℕ → ℝ)
    (recurrence : ∀ k, k0≤k →
      (∑ i ∈ range (d+1),c i*window i (jet d a) k)=0) : ∀ j≤d, c j=0 := by
  have top : a d≠0 := by
    rw [lead]
    exact mul_ne_zero nz (by exact_mod_cast (pos adj m _ _ _ h).ne')
  exact Sharp192.minimum a _ _ top c recurrence

#print axioms repeat_edge
#print axioms pos
#print axioms minimum
end
end Matching192
