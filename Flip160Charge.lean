import Flip160Vertical
open Tile148 (spin)
noncomputable section
namespace Flip160

theorem global_flip (p q : Bool) : spin (!p)*spin (!q)=spin p*spin q := by
  cases p <;> cases q <;> norm_num [spin]

theorem mirror_pair (t : ℝ) (a p b q : Bool) (h : jump t a b≠0) :
    mirrorSign a (!p)*mirrorSign b (!q)=mirrorSign a p*mirrorSign b q := by
  by_cases e : a=b
  · subst b
    cases a
    · rfl
    exact global_flip p q
  exact (h (by rw [jump_iff,if_neg e])).elim

theorem mirror_center (t : ℝ) (a p : Bool) (h : jump t a false≠0) :
    mirrorSign a (!p)=mirrorSign a p := by
  cases a
  · rfl
  exact (h (by rw [jump_iff,if_neg (by decide)])).elim

theorem mirror_vertical (t : ℝ) (a p : Bool) (h : turn t p≠0) :
    mirrorSign (!a) p=mirrorSign a p := by
  cases p
  · cases a <;> simp [mirrorSign,spin]
  exact (h rfl).elim

/-- Append one row to a charge eigenvalue. -/
def append (z : ℝ) (a p : Bool) := spin p*z + spin a*(1-spin p)
def mirrorBit (a p : Bool) := a && p

theorem bit_sign (a p : Bool) : spin (mirrorBit a p)=mirrorSign a p := by
  cases a <;> cases p <;> rfl

def chargeFrom : ℝ → List (Bool × Bool) → ℝ
  | z,[] => z
  | z,(a,p)::l => chargeFrom (append z a p) l

def parityFrom : Bool → List (Bool × Bool) → Bool
  | b,[] => b
  | b,(a,p)::l => parityFrom (Bool.xor b (mirrorBit a p)) l

/-- The mirror sign is the integer charge reduced modulo eight. -/
def residue (z : ℝ) (b : Bool) := ∃ m : ℤ,z=1+2*(1-spin b)+8*(m:ℝ)

theorem residue_step (z : ℝ) (b a p : Bool) (e : residue z b) :
    residue (append z a p) (Bool.xor b (mirrorBit a p)) := by
  obtain ⟨m,rfl⟩ := e
  cases p
  · refine ⟨m,?_⟩
    cases b <;> cases a <;> simp [append,spin,mirrorBit]
  refine ⟨if a || b then -m-1 else -m,?_⟩
  cases b <;> cases a <;> simp [append,spin,mirrorBit] <;> ring

theorem residue_chain (l : List (Bool × Bool)) :
    residue (chargeFrom 1 l) (parityFrom false l) := by
  have gen (xs : List (Bool × Bool)) (z : ℝ) (b : Bool) (e : residue z b) :
      residue (chargeFrom z xs) (parityFrom b xs) := by
    induction xs generalizing z b with
    | nil => exact e
    | cons w xs ih =>
      obtain ⟨a,p⟩ := w
      exact ih _ _ (residue_step _ _ a p e)
  exact gen l 1 false ⟨0,by norm_num [spin]⟩

/-- A transverse mirror-pair edge is incompatible with adding the two charges. -/
theorem two_branches {t : ℝ} (h : 0<t) :
    0<jump t true true ∧
    append 1 true false+append 1 true false=2 ∧
    append 1 true true+append 1 true true= -6 := by
  rw [jump_iff,if_pos rfl]
  exact ⟨by linarith,by norm_num [append,spin]⟩

/-- At a fixed mirror site one can change the two-row charge by eight. -/
theorem odd_branch {t : ℝ} (h : 0<t) :
    0<jump t false false ∧
    append (append 1 true true) false false= -3 ∧
    append (append 1 true true) false true=5 := by
  rw [jump_iff,if_pos rfl]
  exact ⟨by linarith,by norm_num [append,spin]⟩

#print axioms mirror_pair
#print axioms mirror_center
#print axioms mirror_vertical
#print axioms residue_chain
#print axioms two_branches
#print axioms odd_branch
end Flip160
