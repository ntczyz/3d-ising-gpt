import Bridge155Cut
open scoped Matrix BigOperators
open Finset Mirror150
noncomputable section
namespace Bridge155
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable (D : X → ℝ) (V : X → X → ℝ)

theorem corn_single (a : X) (d : Line X 1) :
    corn a (fun i : Fin 0 => i.elim0) (d 0)=Fin.cons a d := by
  have e : (Fin.snoc (fun i : Fin 0 => i.elim0) (d 0) : Line X 1)=d := by
    funext i
    rw [show i = Fin.last 0 by omega,Fin.snoc_last]
    rfl
  rw [corn,e]

theorem weighted_split (s : X) (u v : Line X (n+1)) (h : Line X (n+2) → ℝ) :
    weighted D V u v h = ∑ d, tri D V s (n+1) u d (fun _ => 1) *
      (∏ i,D (d i)) * tri D V s (n+1) v d h := by
  induction n generalizing s with
  | zero =>
    rw [weighted_first]
    apply sum_congr rfl
    intro d _
    rw [tri_one,tri_one,corn_single]
    simp [row, Fin.prod_univ_succ, before_zero, corn_single]
    ring
  | succ n ih =>
    rw [corner_weight, line_sum]
    apply sum_congr rfl
    intro x _
    simp only [ih x, tri_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.mul_sum,Finset.sum_mul]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro a _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro d _
    rw [row_corner,←row_side]
    ring

#print axioms weighted_split
end Bridge155
