import Corner159Vertical
open Tile148 (spin V)
open Finset Mirror150 Flip158 Bridge155 Bridge158 Corner155 Corner158
open scoped Matrix BigOperators
noncomputable section
namespace Corner159
variable {n : ℕ}

def diagonal (t : ℝ) (c : U) (n : ℕ) :=
  Matrix.diagonal (strings t n) * Flip159.links t c n

def filling (t : ℝ) (c : U) (C : Sq (L n)) :=
  Pauli149.plane t F c • (diagonal t c n * C * diagonal t c n)

def insert (t : ℝ) (C : Sq (L n)) : Sq (L (n+1)) :=
  fun x y => (2:ℝ)⁻¹ * ∑ a,
    atom (parity (Fin.tail x)) (x 0) a * atom (parity (Fin.tail y)) (y 0) a *
      filling t a C (Fin.tail x) (Fin.tail y)

def grow (t : ℝ) (C : Sq (L n)) :=
  kernel (gate t) (n+1) * insert t C * kernel (gate t) (n+1)

def path (t : ℝ) : (n : ℕ) → Sq (L n)
  | 0 => fun _ _ => 1
  | n+1 => grow t (path t n)

theorem entry (C : Sq (L n)) (u v : L n) :
    rep C u v=((2:ℝ)^n)⁻¹ * ∑ x,∑ y,bell u x*C x y*bell v y := by
  rw [rep,back,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
    mul_assoc,Matrix.mul_apply]
  simp only [basis,Matrix.transpose_apply,Matrix.mul_apply,mul_sum,mul_assoc]

theorem filling_ok (t : ℝ) (a : U) (C : Sq (L n)) :
    rep (slab t a C)=filling t a (rep C) := by
  have q (s : ℝ) (B : Sq (L n)) : rep (s • B)=s • rep B := by
    rw [rep,rep,Matrix.mul_smul,Matrix.smul_mul]
  rw [slab,q,rep_mul,rep_mul,wire_rep]
  rfl

theorem core_row (t : ℝ) (C : Sq (L n)) (d e a : U) (u v x : L n) :
    (∑ z,bell (Fin.cons d u) (Fin.cons a x) *
      core (Pauli149.plane t F) (V t) C (Fin.cons a x) z * bell (Fin.cons e v) z) =
      atom (parity u) d a * atom (parity v) e a *
        ∑ y,bell u x*slab t a C x y*bell v y := by
  rw [line_sum,sum_comm,mul_sum]
  simp only [Flip158.core_entry,bell_cons,mul_ite,mul_zero,ite_mul,zero_mul,sum_ite_eq,
    mem_univ,ite_true]
  exact sum_congr rfl (fun _ _ => by ring)

theorem core_rep (t : ℝ) (C : Sq (L n)) :
    rep (core (Pauli149.plane t F) (V t) C)=insert t (rep C) := by
  ext u v
  rw [←Fin.cons_self_tail u,←Fin.cons_self_tail v,entry,line_sum,insert]
  simp only [core_row,Fin.tail_cons,Fin.cons_zero,←filling_ok,entry,←mul_sum]
  rw [pow_succ,mul_inv,mul_sum,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem path_ok (t : ℝ) (n : ℕ) :
    rep (square (Pauli149.plane t F) (V t) n)=path t n := by
  induction n with
  | zero =>
    ext x y
    simp [entry,square,rect_zero,bell_zero,path]
  | succ n ih =>
    rw [grow_square,Flip155.kernel_sym,rep_mul,rep_mul,vertical_rep,core_rep,ih,path,grow]

theorem model (t : ℝ) (c : U) (n : ℕ) :
    rep (Corner156.dressed t F c n)=diagonal t c n * path t n := by
  rw [Corner156.as_product,rep_mul,wire_rep,path_ok]
  rfl

#print axioms entry
#print axioms filling_ok
#print axioms core_rep
#print axioms path_ok
#print axioms model
end Corner159
