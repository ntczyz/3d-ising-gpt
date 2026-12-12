import Corner159Gate
import Corner159Charge
open Tile148 (spin V)
open Finset Mirror150 Flip158 Bridge155 Bridge158 Corner155 Corner158
open scoped Matrix BigOperators
noncomputable section
namespace Corner159
variable {n : ℕ}

theorem prod_cons (B : U → U → ℝ) (a b : U) (u v : L n) :
    kernel B (n+1) (Fin.cons a u) (Fin.cons b v)=B a b*kernel B n u v := by
  rw [kernel,Fin.prod_univ_succ]; simp [kernel]

theorem kernel_bell (t : ℝ) (x w : L n) :
    ∑ y,kernel (V t) n x y * bell w y =
    ∑ z,bell z x * kernel (gate t) n z w := by
  induction n with
  | zero => simp [kernel,bell_zero]
  | succ n ih =>
    rw [←Fin.cons_self_tail x,←Fin.cons_self_tail w]
    generalize x 0 = a
    generalize w 0 = d
    generalize Fin.tail x = u
    generalize Fin.tail w = v
    rw [line_sum,line_sum (f:=fun z => bell z _*_)]
    simp only [prod_cons,bell_cons]
    have p (b : U) (z : L n) :
        atom (parity z) b a * bell z u * (gate t b d * kernel (gate t) n z v) =
        (atom (parity v) b a*gate t b d)*(bell z u*kernel (gate t) n z v) := by
      by_cases e : kernel (gate t) n z v=0
      · simp [e]
      rw [parity_gate _ _ _ e]; ring
    have q (b : U) (y : L n) :
        V t a b * kernel (V t) n u y * (atom (parity v) d b * bell v y) =
        (V t a b * atom (parity v) d b) * (kernel (V t) n u y * bell v y) :=
      mul_mul_mul_comm _ _ _ _
    simp only [p,q,←mul_sum,←sum_mul]
    rw [atom_sum _ (parity_sq _),ih]

theorem vertical_rep (t : ℝ) (n : ℕ) :
    rep (kernel (V t) n : Sq (L n))=kernel (gate t) n := by
  have h : kernel (V t) n * basis n=basis n * kernel (gate t) n := by
    ext x w
    exact kernel_bell t x w
  rw [rep,mul_assoc,h,←mul_assoc,back,Bridge158.inverse,one_mul]

theorem dressed_rep (t : ℝ) (c : U) (n : ℕ) :
    rep (Corner156.dressed t F c (n+1)) =
      Matrix.diagonal (strings t (n+1)) * Flip159.links t c (n+1) *
      (kernel (gate t) (n+1) *
        rep (core (Pauli149.plane t F) (V t) (square (Pauli149.plane t F) (V t) n)) *
        kernel (gate t) (n+1)) := by
  rw [Corner156.as_product,rep_mul,wire_rep,grow_square,Flip155.kernel_sym,
    rep_mul,rep_mul,vertical_rep]

#print axioms kernel_bell
#print axioms vertical_rep
#print axioms dressed_rep
end Corner159
