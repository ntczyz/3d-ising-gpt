import Corner156Cross
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Flip155
open scoped BigOperators Matrix
noncomputable section
namespace Corner156
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "U" => Config I

theorem head_const (t : ℝ) (c b : U) (n : ℕ) :
    (∏ u : Line U (n+1),V t c (u 0)) =
    (∏ u : Line U (n+1),V t (Tile148.flip b c) (u 0)) := by
  let e := Equiv.ofBijective _ (alt_sq (n:=n+1) b).bijective
  rw [←Equiv.prod_comp e (fun u : Line U (n+1) => V t (Tile148.flip b c) (u 0))]
  apply prod_congr rfl
  intro u _
  change _ = V t (Tile148.flip b c) (alt b u 0)
  rw [alt,Fin.cons_zero,←vertical_same]

theorem prod_wire (t : ℝ) (F : Finset (I×I)) (c b : U) (n : ℕ) :
    (∏ u,weight t F c n u) = ∏ u,weight t F (Tile148.flip b c) n u := by
  cases n with
  | zero => simp [weight,wire]
  | succ n =>
    have p (a : U) (u : Line U (n+1)) :
        weight t F a (n+1) u = plane t F (u 0)*V t a (u 0)*
          weight t F (u 0) n (Fin.tail u) := by
      simpa [weight] using wire_cons (plane t F) (V t) a (u 0) (Fin.tail u)
    simp only [p,prod_mul_distrib]
    rw [head_const t c b n]

theorem det_flip (t : ℝ) (F : Finset (I×I)) (c b : U) (n : ℕ) :
    (dressed t F c n).det = (dressed t F (Tile148.flip b c) n).det := by
  rw [as_product,as_product,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,
    Matrix.det_diagonal,prod_wire t F c b n]

theorem det_square (t : ℝ) (F : Finset (I×I)) (b : U) (hb : ∀ e∈F,b e.1≠b e.2)
    (c : U) (n : ℕ) :
    (dressed t F c n).det ^ 2 = scale t F n ^ Fintype.card (Line U n) := by
  rw [sq,←cross_det t F b hb c n,←det_flip]

#print axioms prod_wire
#print axioms det_flip
#print axioms det_square
end Corner156
