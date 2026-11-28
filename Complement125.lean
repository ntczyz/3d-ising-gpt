import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basic
import Mathlib.Tactic.Ring

namespace Complement125
variable {F : Type} [Field F]

def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def walsh : (n : Nat) → (Cube n → F) → Cube n → F
  | 0, f, s => f s
  | n+1, f, (b,s) =>
    if b then walsh n (fun t => f (false,t)) s - walsh n (fun t => f (true,t)) s
    else walsh n (fun t => f (false,t)) s + walsh n (fun t => f (true,t)) s

theorem linear (n) (a b : F) (f g : Cube n → F) (s) :
    walsh n (fun t => a * f t + b * g t) s = a * walsh n f s + b * walsh n g s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases s with ⟨q,s⟩
    cases q <;> simp only [walsh, Bool.false_eq_true, if_false, if_true] <;>
      rw [ih, ih] <;> ring

theorem twice (n) (f : Cube n → F) (s) :
    walsh n (walsh n f) s = 2^n * f s := by
  induction n with
  | zero => simp [walsh]
  | succ n ih =>
    have plus (f g : Cube n → F) :
        walsh n (fun t => f t + g t) = fun t => walsh n f t + walsh n g t := by
      funext t
      simpa using linear n 1 1 f g t
    have minus (f g : Cube n → F) :
        walsh n (fun t => f t - g t) = fun t => walsh n f t - walsh n g t := by
      funext t
      simpa [sub_eq_add_neg] using linear n 1 (-1) f g t
    rcases s with ⟨q,s⟩
    cases q <;> simp only [walsh, Bool.false_eq_true, if_false, if_true, plus, minus, ih, pow_succ] <;> ring

def flip : (n : Nat) → Cube n → Cube n
  | 0, s => s
  | n+1, (b,s) => (!b, flip n s)

def parity : (n : Nat) → Cube n → F
  | 0, _ => 1
  | n+1, (b,s) => if b then -(parity n s) else parity n s

theorem modulation (n) (f : Cube n → F) (s) :
    walsh n (fun t => parity n t * f t) s = walsh n f (flip n s) := by
  induction n with
  | zero => simp [parity, walsh, flip]
  | succ n ih =>
    have neg (g : Cube n → F) (s) :
        walsh n (fun t => -(parity n t * g t)) s = -(walsh n g (flip n s)) := by
      have h := linear n (-1) 0 (fun t => parity n t * g t) g s
      simpa [ih] using h
    rcases s with ⟨q,s⟩
    cases q <;> simp [walsh, parity, flip, ih, neg, sub_eq_add_neg]

theorem parity_sq (n) (s : Cube n) : parity n s * parity n s = (1 : F) := by
  induction n with
  | zero => simp [parity]
  | succ n ih => rcases s with ⟨q,s⟩; cases q <;> simp [parity,ih]

theorem walsh_complement (n) (f : Cube n → F) (s) :
    walsh n (fun t => f (flip n t)) s = parity n s * walsh n f s := by
  induction n with
  | zero => simp [parity, walsh, flip]
  | succ n ih =>
    rcases s with ⟨q,s⟩
    cases q <;> simp [walsh, parity, flip, ih (fun t => f (false,t)), ih (fun t => f (true,t))] <;> ring

def gram (n) (weight f : Cube n → F) :=
  walsh n (fun s => weight s * walsh n f s)

theorem gram_complement (n) (p f : Cube n → F) (s) :
    gram n p (fun t => f (flip n t)) s = gram n p f (flip n s) := by
  unfold gram
  simp_rw [walsh_complement]
  have idw : (fun t => p t * (parity n t * walsh n f t)) =
      fun t => parity n t * (p t * walsh n f t) := by funext t; ring
  rw [idw,modulation]

theorem gram_product (n) (p q f : Cube n → F) (c : F)
    (dual : ∀ s, p s * q s = c) (s) :
    gram n p (gram n q f) s = ((2:F)^n)^2 * c * f s := by
  unfold gram
  simp_rw [twice]
  have eqw : (fun t => p t * (2 ^ n * (q t * walsh n f t))) =
      (fun t => (2 ^ n * c) * walsh n f t + 0 * f t) := by
    funext t
    rw [← dual t]
    ring
  rw [eqw, linear, twice]
  ring

-- Graph of the Schur complement, with an existential eliminated coordinate.
def residual {A B C : Type} [Zero A] [Zero C]
    (G : A × B × C → A × B × C) (x y : B) : Prop :=
  ∃ a c, G (a,x,0) = (0,y,c)

def rev {A B C : Type} (v : A × B × C) : C × B × A := (v.2.2,v.2.1,v.1)

theorem swap_residual {A B C : Type} [Zero A] [Zero C]
    (G H : A × B × C → A × B × C)
    (left : ∀ v, H (G v) = v) (right : ∀ v, G (H v) = v) (x y : B) :
    residual G x y ↔ residual (fun v => rev (H (rev v))) y x := by
  constructor
  · rintro ⟨a,c,h⟩
    refine ⟨c,a,?_⟩
    change rev (H (0,y,c)) = _
    rw [← h,left]
    rfl
  · rintro ⟨c,a,h⟩
    have h' := congrArg rev h
    change H (0,y,c) = (a,x,0) at h'
    exact ⟨a,c, by rw [← h',right]⟩

-- A source supported on one tier may also probe the full, shifted resolvent.
theorem shifted_response {I : Type} (G H : (I → F) →ₗ[F] (I → F))
    (s d : F) (u f : I → F) (inverse : H (G u) = d • u)
    (eqn : G u = s • u + f) (i : I) :
    let v := (-s) • G u
    s * H v i - d * v i = s * d * f i := by
  dsimp only
  rw [map_smul, inverse, eqn]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

end Complement125





