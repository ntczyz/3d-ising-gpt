import Flip158
open Finset Flip158 Bridge155 Mirror150 Tile148
open scoped BigOperators Matrix
noncomputable section
namespace Bridge158
variable {n : ℕ}

def phase (d : U) := -A d
def parity (w : L n) := ∏ i, phase (w i)
def amount (w : L n) := ∑ i, (spin (w i false) + spin (w i true))
def eigen (b : ℝ) (w : L n) := b * parity w + amount w

def atom (t : ℝ) (d a : U) :=
  if A a = t * spin (d false) then (if a false then phase d else 1) else 0

def bell : {n : ℕ} → L n → L n → ℝ
  | 0, _, _ => 1
  | _+1, w, x => atom (parity (Fin.tail w)) (w 0) (x 0) * bell (Fin.tail w) (Fin.tail x)

theorem phase_sq (d : U) : phase d ^ 2 = 1 := by
  simp [phase,A,mul_pow,Pauli149.spin_sq]

theorem parity_sq (w : L n) : parity w ^ 2=1 := by
  rw [parity,←prod_pow]
  simp [phase_sq]

theorem parity_cons (d : U) (w : L n) :
    parity (Fin.cons d w) = phase d * parity w := by
  rw [parity,Fin.prod_univ_succ]
  simp [parity]

theorem amount_cons (d : U) (w : L n) :
    amount (Fin.cons d w) = spin (d false)+spin (d true)+amount w := by
  rw [amount,Fin.sum_univ_succ]
  simp [amount]

theorem bell_zero (w x : L 0) : bell w x=1 := rfl

theorem bell_cons (d a : U) (w x : L n) :
    bell (Fin.cons d w) (Fin.cons a x) = atom (parity w) d a * bell w x := by
  simp [bell]

theorem atom_bar (t : ℝ) (d a : U) : atom t d (bar a) = phase d * atom t d a := by
  rw [atom,atom,A_bar]
  split
  · cases e : a false <;> simp [bar,e,←sq,phase_sq]
  · simp

theorem bell_rev (w x : L n) : bell w (rev x) = parity w * bell w x := by
  induction n with
  | zero => simp [bell_zero,parity]
  | succ n ih =>
    rw [←Fin.cons_self_tail w,←Fin.cons_self_tail x,rev_cons,bell_cons,bell_cons,parity_cons,
      atom_bar,ih]
    ring

#print axioms bell_rev
end Bridge158
