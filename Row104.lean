import Mathlib.Tactic.Ring

namespace Row104

def Marks : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Marks n

def flip : (n : ℕ) → Marks n → Marks n
  | 0, _ => ()
  | _+1, (b,s) => (!b,s)

-- The ghost spin before the left end is fixed to +1. A zero first bond
-- gives the free zero-field chain. The newest bond is u n.
def physical {R : Type*} [CommRing R] (u : ℕ → R) :
    (n : ℕ) → Marks n → Marks n → R
  | 0, _, _ => 1
  | n+1, (b,s), (c,t) =>
    if b == c then physical u n s t else u n * physical u n (flip n s) t

theorem toggle {R : Type*} [CommRing R] (u : ℕ → R) (n : ℕ) (s t : Marks n) :
    physical u n (flip n s) (flip n t) = physical u n s t := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨b,s⟩ := s
    obtain ⟨c,t⟩ := t
    cases b <;> cases c <;> rfl

theorem move_flip {R : Type*} [CommRing R] (u : ℕ → R) (n : ℕ) (s t : Marks n) :
    physical u n s (flip n t) = physical u n (flip n s) t := by
  cases n with
  | zero => rfl
  | succ n =>
    obtain ⟨b,s⟩ := s
    obtain ⟨c,t⟩ := t
    cases b <;> cases c <;> rfl

-- Gram of the two-component extension: unmarked vector (v,0);
-- marked vector (u Gamma v,v). Second component has weight 1-u².
def gram {R : Type*} [CommRing R] (u : ℕ → R) :
    (n : ℕ) → Marks n → Marks n → R
  | 0, _, _ => 1
  | n+1, (false,s), (false,t) => gram u n s t
  | n+1, (true,s), (false,t) => u n * gram u n (flip n s) t
  | n+1, (false,s), (true,t) => u n * gram u n s (flip n t)
  | n+1, (true,s), (true,t) =>
    u n^2 * gram u n (flip n s) (flip n t) + (1-u n^2)*gram u n s t

theorem all_marks {R : Type*} [CommRing R] (u : ℕ → R) (n : ℕ) (s t : Marks n) :
    gram u n s t = physical u n s t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    obtain ⟨c,t⟩ := t
    cases b <;> cases c <;> simp only [gram,physical,ih,Bool.false_beq,Bool.true_beq]
    all_goals first | rfl | exact congrArg (fun v => u n*v) (move_flip u n s t) |
      (rw [toggle]; simp; ring)

end Row104
