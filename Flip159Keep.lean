import Flip159Carry
open Tile148 (spin V)
open Finset Mirror150 Flip158 Bridge155 Bridge158 Corner158 Corner159
open scoped Matrix BigOperators
noncomputable section
namespace Flip159
variable {n k : ℕ}

theorem move_zero_charge (d e : U) (w : L n) :
    charges (n+2) (move n 0 (Fin.cons d (Fin.cons e w)))=
      charges (n+2) (Fin.cons d (Fin.cons e w)) := by
  rw [move_zero,charge_cons,charge_cons,charge_cons,charge_cons,parity_cons,parity_cons]
  rw [phase_right,show spin (left d false)= -spin (d false) from s_left d,neg_mul,neg_mul_neg]
  rfl

theorem move_charges (i : Fin (n+1)) (w : L (n+2)) :
    charges (n+2) (move n i w)=charges (n+2) w := by
  have h (k : ℕ) (x : L (k+2)) : charges (k+2) (move k 0 x)=charges (k+2) x := by
    simpa only [Fin.cons_self_tail] using
      move_zero_charge (x 0) ((Fin.tail x) 0) (Fin.tail (Fin.tail x))
  induction n with
  | zero =>
    rw [show i=0 by apply Fin.ext;simp]
    exact h 0 w
  | succ n ih =>
    refine Fin.cases (h (n+1) w) (fun j => ?_) i
    rw [←Fin.cons_self_tail w,move_succ,charge_cons,charge_cons,move_parity,ih]

theorem step_keep (p q : L n → ℝ) (g : L n → L n)
    (keep : ∀ w,charges n (g w)=charges n w) {v w : L n} (e : step p q g v w≠0) :
    charges n v=charges n w := by
  by_cases f : v=w
  · rw [f]
  by_cases h : v=g w
  · rw [h,keep]
  exact (e (by simp [step,f,h])).elim

theorem gate_keep (t : ℝ) (c : U) (i : Fin n) {v w : L n}
    (h : gate t c n i v w≠0) : charges n v=charges n w := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [gate_zero,anchor]
      apply step_keep
      intro x
      rw [charge_cons,charges]
      rfl
    cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
      rw [gate_succ,inner]
      exact step_keep _ _ _ (move_charges j)

theorem ordered_keep (M : Fin k → Sq (L n))
    (h : ∀ i v w, M i v w≠0 → charges n v=charges n w)
    {v w : L n} (p : ordered k M v w≠0) : charges n v=charges n w := by
  induction k generalizing v with
  | zero =>
    by_cases f : v=w
    · rw [f]
    exact (p (by simp [ordered,Matrix.one_apply,f])).elim
  | succ k ih =>
    rw [ordered,Matrix.mul_apply] at p
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero p
    exact (h 0 v z (left_ne_zero_of_mul hz)).trans
      (ih (Fin.tail M) (fun i => h i.succ) (right_ne_zero_of_mul hz))

theorem links_keep (t : ℝ) (c : U) {v w : L n} (h : links t c n v w≠0) :
    charges n v=charges n w :=
  ordered_keep _ (fun i _ _ e => gate_keep t c i e) h

theorem wire_keep (t : ℝ) (c : U) {v w : L n}
    (h : rep (Matrix.diagonal (Corner156.weight t F c n)) v w≠0) :
    charges n v=charges n w := by
  rw [Corner159.wire_rep,Matrix.diagonal_mul] at h
  exact links_keep t c (right_ne_zero_of_mul h)

theorem product_restore (c : U) (w : L n) (i : Fin n) :
    productBit c n i w= -(charges n w i)*before (A c) (charges n w) i := by
  have p : before (A c) (charges n w) i ^ 2=1 := by
    unfold before
    split
    · rw [A_sr,mul_pow,s_sq,r_sq,one_mul]
    exact charges_sq _ _
  rw [carry c w i,←neg_mul,neg_neg,mul_assoc,←sq,p,mul_one]

theorem wire_bits (t : ℝ) (c : U) {v w : L n}
    (h : rep (Matrix.diagonal (Corner156.weight t F c n)) v w≠0) (i : Fin n) :
    productBit c n i v=productBit c n i w := by
  rw [product_restore,product_restore,wire_keep t c h]

#print axioms gate_keep
#print axioms links_keep
#print axioms wire_keep
#print axioms wire_bits
end Flip159
