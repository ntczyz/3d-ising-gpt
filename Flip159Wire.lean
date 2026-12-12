import Flip159Gate
open Tile148 (spin V)
open Finset Mirror150 Flip158 Bridge155 Bridge158 Corner155 Corner158
open scoped Matrix BigOperators
noncomputable section
namespace Flip159
variable {n k : ℕ}

def ordered : (k : ℕ) → (Fin k → Sq (L n)) → Sq (L n)
  | 0, _ => 1
  | k+1, f => f 0 * ordered k (Fin.tail f)

theorem ordered_rep (d : Fin k → L n → ℝ) (m : Fin k → Sq (L n))
    (h : ∀ i, rep (Matrix.diagonal (d i))=m i) :
    rep (Matrix.diagonal (fun x => ∏ i,d i x))=ordered k m := by
  induction k with
  | zero =>
    have e : Matrix.diagonal (fun _ : L n => (1:ℝ))=(1 : Sq (L n)) := by
      ext x y
      rw [Matrix.one_apply,Matrix.diagonal_apply]
    have q : (fun x => ∏ i,d i x)=(fun _ : L n => (1:ℝ)) := by funext x;simp
    rw [q,e,rep,mul_one,back,Bridge158.inverse,ordered]
  | succ k ih =>
    have p : Matrix.diagonal (fun x => ∏ i,d i x)=
        Matrix.diagonal (d 0)*Matrix.diagonal (fun x => ∏ i : Fin k,Fin.tail d i x) := by
      rw [Matrix.diagonal_mul_diagonal]
      apply congrArg Matrix.diagonal
      funext x
      rw [Fin.prod_univ_succ]
      rfl
    rw [ordered,p,rep_mul,h,ih (Fin.tail d) (Fin.tail m) (fun i => h i.succ)]

def links (t : ℝ) (c : U) (n : ℕ) : Sq (L n) := ordered n (gate t c n)

theorem links_rep (t : ℝ) (c : U) (n : ℕ) :
    rep (Matrix.diagonal (fun x : L n => ∏ i,V t (before c x i) (x i)))=links t c n :=
  ordered_rep (link t c) (gate t c n) (gate_rep t c)

theorem wire_rep (t : ℝ) (c : U) (n : ℕ) :
    rep (Matrix.diagonal (Corner156.weight t F c n))=
      rep (Matrix.diagonal (fun x : L n => ∏ i,Pauli149.plane t F (x i))) * links t c n := by
  rw [←links_rep,←rep_mul,Matrix.diagonal_mul_diagonal]
  apply congrArg rep
  apply congrArg Matrix.diagonal
  funext x
  rw [Corner156.weight,wire,prod_mul_distrib]

theorem commute_gates (t : ℝ) (c : U) (i j : Fin n) :
    gate t c n i * gate t c n j = gate t c n j * gate t c n i := by
  rw [←gate_rep,←gate_rep,←rep_mul,←rep_mul,Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

#print axioms ordered_rep
#print axioms links_rep
#print axioms wire_rep
#print axioms commute_gates
end Flip159
