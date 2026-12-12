import Flip159Wire
open Tile148 (spin V)
open Finset Mirror150 Flip158 Bridge155 Bridge158 Corner155 Corner158
open scoped Matrix BigOperators
noncomputable section
namespace Corner159
variable {n : ℕ}

def charges : (n : ℕ) → L n → Fin n → ℝ
  | 0,_ => Fin.elim0
  | n+1,w => Fin.cons (parity (Fin.tail w) * spin (w 0 false))
      (charges n (Fin.tail w))

theorem charge_cons (w : L n) (d : U) :
    charges (n+1) (Fin.cons d w) =
      Fin.cons (parity w * spin (d false)) (charges n w) := by simp [charges]

theorem charge_exact (w x : L n) (nz : bell w x≠0) (i : Fin n) :
    charges n w i=A (x i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [←Fin.cons_self_tail w,←Fin.cons_self_tail x,bell_cons] at nz
    have h := Flip159.atom_support _ _ _ (left_ne_zero_of_mul nz)
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [charges,Fin.cons_zero]
      exact h.symm
    · rw [charges,Fin.cons_succ]
      exact ih _ _ (right_ne_zero_of_mul nz) j

def strings (t : ℝ) (n : ℕ) (w : L n) := ∏ i,(1+t*charges n w i)

theorem plane_column (t : ℝ) (n : ℕ) :
    Matrix.diagonal (fun x : L n => ∏ i,Pauli149.plane t F (x i)) * basis n =
      basis n * Matrix.diagonal (strings t n) := by
  ext x w
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,basis,mul_comm]
  by_cases e : bell w x=0
  · rw [e,zero_mul,zero_mul]
  congr 1
  unfold strings
  apply prod_congr rfl
  intro i _
  simp [Pauli149.plane,F,Pauli149.pair,charge_exact w x e i,A,mul_assoc]

theorem plane_rep (t : ℝ) (n : ℕ) :
    rep (Matrix.diagonal (fun x : L n => ∏ i,Pauli149.plane t F (x i))) =
      Matrix.diagonal (strings t n) := by
  rw [rep,mul_assoc,plane_column,←mul_assoc,back,Bridge158.inverse,one_mul]

theorem wire_rep (t : ℝ) (c : U) (n : ℕ) :
    rep (Matrix.diagonal (Corner156.weight t F c n)) =
      Matrix.diagonal (strings t n) * Flip159.links t c n := by
  rw [Flip159.wire_rep,plane_rep]

#print axioms charge_exact
#print axioms plane_rep
#print axioms wire_rep
end Corner159
