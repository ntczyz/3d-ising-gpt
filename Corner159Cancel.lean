import Corner159Core
import Corner156Sum
open Tile148 (spin V)
open Finset Mirror150 Flip158 Bridge155 Bridge158 Corner155 Corner158
open scoped Matrix BigOperators
noncomputable section
namespace Corner159
variable {n : ℕ}

theorem flip_fill (t : ℝ) (c : U) (u v : L n) :
    filling t (bar c) (path t n) u v = parity u*parity v*filling t c (path t n) u v := by
  let C := square (Pauli149.plane t F) (V t) n
  have h (x y : L n) : slab t (bar c) C (rev x) (rev y)=slab t c C x y := by
    rw [slab_entry,slab_entry,W_rev,W_rev,D_bar,
      rev_entry (rev_comm (M:=C) (fun b => square_comm t b n)),rev_rev]
  let e := Equiv.ofBijective _ (show Function.Involutive (rev (n:=n)) from rev_rev).bijective
  rw [←path_ok,←filling_ok,←filling_ok,entry,entry]
  rw [mul_left_comm (parity u * parity v)]
  congr 1
  rw [mul_sum]
  refine Fintype.sum_equiv e.symm _ _ (fun x => ?_)
  rw [←rev_rev x]
  change (∑ y, bell u (rev (rev x))*slab t (bar c) C (rev (rev x)) y*bell v y) =
    parity u * parity v * ∑ y,bell u (e.symm (rev (rev x))) * slab t c C (e.symm (rev (rev x))) y * bell v y
  rw [show e.symm (rev (rev x))=rev x from e.symm_apply_apply (rev x)]
  rw [←Equiv.sum_comp e (fun y => bell u (rev (rev x))*slab t (bar c) C (rev (rev x)) y*bell v y),mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  change bell u (rev (rev x))*slab t (bar c) C (rev (rev x)) (rev y)*bell v (rev y) = _
  rw [h,bell_rev u (rev x),bell_rev v y]
  ring

def selected (t : ℝ) (C : Sq (L n)) (x y : L (n+1)) (a : U) :=
  atom (parity (Fin.tail x)) (x 0) a * atom (parity (Fin.tail y)) (y 0) a *
    filling t a C (Fin.tail x) (Fin.tail y)

theorem flip_selected (t : ℝ) (x y : L (n+1)) (a : U) :
    selected t (path t n) x y (bar a) =
      parity x * parity y * selected t (path t n) x y a := by
  rw [selected,selected,flip_fill,atom_bar,atom_bar]
  have f (v : L (n+1)) : parity v=phase (v 0)*parity (Fin.tail v) := by
    simpa using parity_cons (v 0) (Fin.tail v)
  rw [f x,f y]
  ring

def reduced (t : ℝ) (C : Sq (L n)) : Sq (L (n+1)) :=
  fun x y => if parity x=parity y then
    ∑ a ∈ univ.filter (fun a : U => a false=false),selected t C x y a
    else 0

theorem reduce (t : ℝ) (n : ℕ) : insert t (path t n)=reduced t (path t n) := by
  ext x y
  change (2:ℝ)⁻¹ * (∑ a,selected t (path t n) x y a)=_
  rw [Corner156.halves (fun _ => true) false rfl]
  have h (a : U) : Tile148.flip (fun _ => true) a=bar a := rfl
  simp only [h,flip_selected,←one_add_mul,←mul_sum]
  rw [reduced]
  split
  · rename_i e
    rw [e,←sq,parity_sq]
    ring
  · rename_i e
    have p : parity x*parity y= -1 := by
      have q : (parity x-parity y)*(parity x+parity y)=0 := by
        nlinarith only [parity_sq x,parity_sq y]
      have k := (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr e)
      rw [eq_neg_of_add_eq_zero_left k,neg_mul,←sq,parity_sq]
    rw [p]
    ring

#print axioms flip_fill
#print axioms flip_selected
#print axioms reduce
end Corner159
