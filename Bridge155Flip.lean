import Bridge155
open scoped Matrix BigOperators
open Finset Mirror150
noncomputable section
namespace Bridge155
variable {X : Type*} {m n : ℕ}

def swapGrid (a : Line (Line X m) n) : Line (Line X n) m := fun j i => a i j

def swapEquiv (X : Type*) (m n : ℕ) : Line (Line X m) n ≃ Line (Line X n) m where
  toFun := swapGrid
  invFun := swapGrid
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem before_swap (u : Line X m) (a : Line (Line X m) n) (i : Fin n) (j : Fin m) :
    before u a i j = before (u j) (swapGrid a j) i := by
  unfold before
  split <;> rfl

theorem grid_swap (D : X → ℝ) (V : X → X → ℝ) (u : Line X m) (v : Line X n)
    (a : Line (Line X m) n) :
    grid D V v u (swapGrid a) = grid D V u v a := by
  rw [grid,grid,prod_comm]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  rw [before_swap v,before_swap u]
  exact mul_right_comm _ _ _

theorem rect_swap [Fintype X] [DecidableEq X] (D : X → ℝ) (V : X → X → ℝ)
    (u : Line X m) (v : Line X n) :
    rect D V u v = rect D V v u := by
  exact Fintype.sum_equiv (swapEquiv X m n) _ _ (fun a => (grid_swap D V u v a).symm)

theorem square_symm [Fintype X] [DecidableEq X] (D : X → ℝ) (V : X → X → ℝ)
    (n : ℕ) : (square D V n)ᵀ = square D V n := by
  ext u v
  exact rect_swap D V v u

#print axioms grid_swap
#print axioms rect_swap
#print axioms square_symm
end Bridge155
