import Tile148
namespace Bridge160

def One {I : Type*} (u v : I → Bool) : Prop :=
  ∃ k, u k ≠ v k ∧ ∀ j, j≠k → u j = v j

theorem One.symm {I : Type*} {u v : I → Bool} (h : One u v) : One v u := by
  obtain ⟨k,ne,eq⟩ := h
  exact ⟨k,Ne.symm ne,fun j h => (eq j h).symm⟩

variable {n i j : ℕ}

theorem One.cons {u v : Fin n → Bool} (h : One u v) (b : Bool) :
    One (Fin.cons b u) (Fin.cons b v) := by
  obtain ⟨k,ne,eq⟩ := h
  refine ⟨k.succ, by simpa only [Fin.cons_succ] using ne, ?_⟩
  intro j
  refine Fin.cases ?_ (fun a => ?_) j
  · simp
  · intro e
    rw [Fin.cons_succ,Fin.cons_succ]
    exact eq a (fun q => e (congrArg Fin.succ q))

theorem One.front (u : Fin n → Bool) : One (Fin.cons false u) (Fin.cons true u) := by
  refine ⟨0,by simp,?_⟩
  intro j
  refine Fin.cases ?_ (fun a => ?_) j <;> simp

/-- Prepend false in the first half and true in the reversed second half. -/
def gray : (n : ℕ) → ℕ → Fin n → Bool
  | 0, _ => fun k => k.elim0
  | n+1, i => if i<2^n then Fin.cons false (gray n i)
    else Fin.cons true (gray n (2^n*2-1-i))

theorem gray_inj (hi : i<2^n) (hj : j<2^n) (e : gray n i = gray n j) : i=j := by
  induction n generalizing i j with
  | zero => simp only [pow_zero] at *; omega
  | succ n ih =>
    rw [pow_succ] at hi hj
    rw [gray,gray] at e
    split at e <;> split at e
    · exact ih (by assumption) (by assumption) (by simpa using congrArg Fin.tail e)
    · have x := congrFun e 0
      simp at x
    · have x := congrFun e 0
      simp at x
    · have p : 2^n*2-1-i = 2^n*2-1-j :=
        ih (by omega) (by omega) (by simpa using congrArg Fin.tail e)
      omega

theorem gray_step (hi : i+1<2^n) : One (gray n i) (gray n (i+1)) := by
  induction n generalizing i with
  | zero => simp only [pow_zero] at hi; omega
  | succ n ih =>
    rw [pow_succ] at hi
    rw [gray,gray]
    by_cases h : i+1<2^n
    · rw [if_pos (by omega),if_pos h]
      exact (ih h).cons false
    rw [if_neg h]
    by_cases k : i<2^n
    · rw [if_pos k,show 2^n*2-1-(i+1)=i by omega]
      exact One.front _
    rw [if_neg k,show 2^n*2-1-i=(2^n*2-1-(i+1))+1 by omega]
    exact (ih (i:=2^n*2-1-(i+1)) (by omega)).symm.cons true

def axis (n : ℕ) : Fin (2^n) → Fin n → Bool := fun k => gray n k.val

theorem axis_inj (n : ℕ) : Function.Injective (axis n) :=
  fun i j e => Fin.ext (gray_inj i.isLt j.isLt e)

#print axioms gray_inj
#print axioms gray_step
#print axioms axis_inj
end Bridge160
