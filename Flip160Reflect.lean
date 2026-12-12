import Flip160Fold
open Tile148 (spin)
open Flip158
open scoped BigOperators Matrix
noncomputable section
namespace Flip160
variable {n : ℕ}

def crossed (t : ℝ) (x y : U) := bond t (x false) (y true)*bond t (x true) (y false)

theorem crossed_rule (t : ℝ) (a p b q : Bool) (x y : U) :
    crossed t x y*(B a p x*B b q y) =
      stay t a b*(B a p x*B b q y)+spin b*jump t a b*(B a (!p) x*B b (!q) y) := by
  have h := double t a p b q x (reflect y)
  rw [reflection,reflection] at h
  have e : both t x (reflect y)=crossed t x y := rfl
  rw [e] at h
  cases b <;> cases q <;> simp [mirrorSign,spin] at h ⊢ <;> first | exact h | linear_combination -h

theorem negative_crossing {t : ℝ} (h : 0<t) : spin true * jump t true true < 0 := by
  rw [jump_iff,if_pos rfl,show spin true= -1 from rfl]
  linarith

def mirrorLine (x : L n) : L n := fun i => reflect (x i)

theorem parity_shift (l : List (Bool × Bool)) (b : Bool) :
    spin (parityFrom b l)=spin b*spin (parityFrom false l) := by
  induction l generalizing b with
  | nil => simp [parityFrom,spin]
  | cons d l ih =>
    obtain ⟨a,p⟩ := d
    rw [parityFrom,parityFrom,ih,ih (Bool.xor false _)]
    cases a <;> cases p <;> cases b <;> simp [spin,mirrorBit]

theorem ket_mirror (w x : L n) :
    ket w (mirrorLine x)=spin (parityFrom false (bits w))*ket w x := by
  induction n with
  | zero => simp [ket,bits,parityFrom,spin]
  | succ n ih =>
    have f (d : U) (w : L n) : mirrorLine (Fin.cons d w)=Fin.cons (reflect d) (mirrorLine w) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [mirrorLine]
    rw [←Fin.cons_self_tail w,←Fin.cons_self_tail x,f,ket_cons,ket_cons,reflection,ih,
      bits_cons,parityFrom,parity_shift _ (Bool.xor false _)]
    simp only [Bool.false_xor,bit_sign]
    ring

theorem folded_residue (w : L n) :
    ∃ m : ℤ,∀ x, (Q 1 n *ᵥ ket w) x =
      (3+8*(m:ℝ))*ket w x - 2*ket w (mirrorLine x) := by
  obtain ⟨m,h⟩ := residue_chain (bits w)
  refine ⟨m,fun x => ?_⟩
  rw [Q_ket,h,ket_mirror]
  ring

#print axioms crossed_rule
#print axioms negative_crossing
#print axioms ket_mirror
#print axioms folded_residue
end Flip160
