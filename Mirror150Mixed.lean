import Mirror150Dual
import OrbitDouble149
open scoped BigOperators Matrix
open Finset Tile148 Pauli149 OrbitInsert149
noncomputable section
namespace Mirror150
variable {I : Type*} [Fintype I] [DecidableEq I]

inductive Cone (I : Type*) [Fintype I] [DecidableEq I] : Mat I → Prop
  | zero : Cone I 0
  | word (u : Label I) : Cone I (Z u)
  | plus {X Y : Mat I} : Cone I X → Cone I Y → Cone I (X+Y)
  | scale {X : Mat I} {r : ℝ} : 0 ≤ r → Cone I X → Cone I (r • X)

namespace Cone
variable {X : Mat I}
theorem one : Cone I 1 := by rw [←neutral]; exact Cone.word _
theorem sum {ι : Type*} {s : Finset ι} {f : ι → Mat I}
    (h : ∀ i ∈ s, Cone I (f i)) : Cone I (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact plus (h i (mem_insert_self _ _)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem trace (h : Cone I X) : 0 ≤ Matrix.trace X := by
  induction h with
  | zero => simp
  | word u => rw [trace_word]; split <;> positivity
  | plus _ _ a b => rw [Matrix.trace_add]; exact add_nonneg a b
  | scale hr _ a => rw [Matrix.trace_smul,smul_eq_mul]; exact mul_nonneg hr a

theorem insert (h : Cone I X) (a : List I) : Cone I (diagonalMark a * X) := by
  induction h with
  | zero => rw [mul_zero]; exact zero
  | word u => rw [mark_action]; exact word _
  | plus _ _ u v => rw [mul_add]; exact plus u v
  | scale hr _ u => rw [Matrix.mul_smul]; exact scale hr u

theorem bracket (h : Cone I X) (a : List I) :
    Cone I (diagonalMark a * X - X * diagonalMark a) := by
  induction h with
  | zero => simp only [mul_zero,zero_mul,sub_zero]; exact zero
  | word u => rw [commutator]; exact scale (by split <;> norm_num) (word _)
  | plus _ _ u v => rw [mul_add,add_mul,add_sub_add_comm]; exact plus u v
  | scale hr _ u => rw [Matrix.mul_smul,Matrix.smul_mul,←smul_sub]; exact scale hr u

theorem anti (h : Cone I X) (a : List I) :
    Cone I (diagonalMark a * X + X * diagonalMark a) := by
  induction h with
  | zero => simp only [mul_zero,zero_mul,add_zero]; exact zero
  | word u =>
    rw [right_mark,mark_action]
    rcases dichotomy a u.2 with e|e
    · rw [e,one_smul]; exact plus (word _) (word _)
    · rw [e,neg_one_smul,add_right_neg]; exact zero
  | plus _ _ u v => rw [mul_add,add_mul,add_add_add_comm]; exact plus u v
  | scale hr _ u => rw [Matrix.mul_smul,Matrix.smul_mul,←smul_add]; exact scale hr u

theorem step (h : Cone I X) (t q : ℝ) (ht : 0 ≤ t) (lt : t ≤ 1) (hq : 1 ≤ q)
    (E : Finset (I × I)) (n : ℕ) :
    Cone I (Mirror149.normT t q E ^ n * X * Mirror149.normT t q E ^ n) := by
  induction h with
  | zero => rw [mul_zero,zero_mul]; exact zero
  | word u =>
    rw [show Z u = Mirror149.Z u by rfl,Mirror149.paths t q (by linarith)]
    exact sum (fun v _ => scale
        ((Mirror149.all_steps (Mirror149.process t q ht lt hq E) n).1 u v) (word v))
  | plus _ _ u v => rw [mul_add,add_mul]; exact plus u v
  | scale hr _ u => rw [Matrix.mul_smul,Matrix.smul_mul]; exact scale hr u

end Cone

-- Right-nested alternating insertions with arbitrary transfer spacings.
def mixed (M : Mat I) : List (List I × ℕ) → Mat I
  | [] => 1
  | (a,n)::l => diagonalMark a * (M^n * mixed M l * M^n)
                  - (M^n * mixed M l * M^n) * diagonalMark a

theorem mixed_nonneg (t q : ℝ) (ht : 0 ≤ t) (lt : t ≤ 1) (hq : 1 ≤ q)
    (E : Finset (I × I)) (l : List (List I × ℕ)) (b : List I) (d c : ℕ) :
    let M := Mirror149.normT t q E
    0 ≤ Matrix.trace (M^c * (diagonalMark b * (M^d * mixed M l * M^d)) * M^c) := by
  have h : Cone I (mixed (Mirror149.normT t q E) l) := by
    induction l with
    | nil => exact Cone.one
    | cons p l ih =>
      rcases p with ⟨a,n⟩
      exact (ih.step t q ht lt hq E n).bracket a
  exact (((h.step t q ht lt hq E d).insert b).step t q ht lt hq E c).trace

#print axioms Cone.bracket
#print axioms Cone.anti
#print axioms mixed_nonneg
end Mirror150
