import Corner157Neighbor
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Corner157
variable {X I : Type*} [Fintype I] [DecidableEq I] {t : ℝ} {n : ℕ}
local notation "U" => Config I

def body (D : X → ℝ) (B : X → X → ℝ) (u v : Line X n)
    (a : Line (Line X (n+1)) (n+1)) :=
  D (a 0 0) * row D B u (a 0 0) (Fin.tail (a 0)) *
    grid D B (a 0) v (Fin.tail a)

theorem grid_top (D : X → ℝ) (B : X → X → ℝ) (x y : X) (u v : Line X n)
    (a : Line (Line X (n+1)) (n+1)) :
    grid D B (Fin.cons x u) (Fin.cons y v) a =
    B x (a 0 0)*B y (a 0 0)*body D B u v a := by
  have f : row D B (Fin.cons x u) y (a 0) =
      D (a 0 0)*B x (a 0 0)*B y (a 0 0)*row D B u (a 0 0) (Fin.tail (a 0)) := by
    generalize a 0=z
    rw [←Fin.cons_self_tail z,row,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,before_cons,before_zero,Fin.tail_cons]
    rfl
  conv_lhs => rw [←Fin.cons_self_tail a,grid_cons,Fin.cons_zero,Fin.tail_cons,f]
  unfold body
  ring

def atHeads (t : ℝ) (F : Finset (I×I)) (u v : Line U n) (x y : U) :=
  square (Pauli149.plane t F) (V t) (n+1) (Fin.cons x u) (Fin.cons y v)

theorem same_pair (t : ℝ) (F : Finset (I×I)) (u v : Line U n) (i : I)
    (x y : U) (same : x i=y i) :
    (1-t^2)*(atHeads t F u v x y + atHeads t F u v (toggle i x) (toggle i y)) =
      (2*(1+t^2))*atHeads t F u v x (toggle i y) := by
  simp only [atHeads,square,rect,grid_top,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [←add_mul,←mul_assoc,local_pair t i _ _ _ same,mul_assoc]

theorem diff_pair (t : ℝ) (F : Finset (I×I)) (u v : Line U n) (i : I)
    (x y : U) (diff : x i≠y i) :
    (1-t^2)*(atHeads t F u v x (toggle i y) + atHeads t F u v (toggle i x) y) =
      (2*(1+t^2))*atHeads t F u v x y := by
  have same : x i=toggle i y i := by
    cases h : x i <;> cases k : y i <;> simp_all [toggle]
  have e : toggle i (toggle i y)=y := by
    funext j
    by_cases d : i=j <;> simp [toggle,d]
  simpa only [e] using same_pair t F u v i x (toggle i y) same

#print axioms grid_top
#print axioms same_pair
#print axioms diff_pair
end Corner157
