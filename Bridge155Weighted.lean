import Bridge155
open Finset
open scoped Matrix BigOperators
noncomputable section
namespace Bridge155
variable {X : Type*} [Fintype X] [DecidableEq X] {m n : ℕ}

def weighted (D : X → ℝ) (V : X → X → ℝ) (u : Line X m) (v : Line X (n+1))
    (h : Line X (m+1) → ℝ) :=
  ∑ a : Line (Line X m) (n+1),grid D V u v a *
    h (Fin.cons (v (Fin.last n)) (a (Fin.last n)))

theorem weighted_first (D : X → ℝ) (V : X → X → ℝ) (u : Line X m) (v : Line X 1)
    (h : Line X (m+1) → ℝ) :
    weighted D V u v h=∑ x,row D V u (v 0) x * h (Fin.cons (v 0) x) := by
  rw [weighted,line_sum]
  simp [grid,row,before_zero,show Fin.last 0=0 from rfl]

theorem weighted_succ (D : X → ℝ) (V : X → X → ℝ) (u : Line X m) (v : Line X (n+2))
    (h : Line X (m+1) → ℝ) :
    weighted D V u v h=∑ x,row D V u (v 0) x * weighted D V x (Fin.tail v) h := by
  rw [weighted,line_sum]
  simp only [grid_cons,weighted,mul_sum,show Fin.last (n+1)=(Fin.last n).succ from rfl,
    Fin.cons_succ,Fin.tail,mul_assoc]

#print axioms weighted_first
#print axioms weighted_succ
end Bridge155
