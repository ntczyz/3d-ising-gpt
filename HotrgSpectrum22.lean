import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace HotrgSpectrum22

noncomputable section

def State : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × State n

def bit (s x : Bool) : ℝ := if s && x then -1 else 1

def character : (n : ℕ) → State n → State n → ℝ
  | 0, _, _ => 1
  | n+1, s, x => bit s.1 x.1 * character n s.2 x.2

def order : (n : ℕ) → State n → ℕ
  | 0, _ => 0
  | n+1, s => (if s.1 then 1 else 0) + order n s.2

def transfer (t : ℝ) : (n : ℕ) → (State n → ℝ) → State n → ℝ
  | 0, f, x => f x
  | n+1, f, x =>
    (1+t)/2 * transfer t n (fun y => f (x.1,y)) x.2 +
    (1-t)/2 * transfer t n (fun y => f (!x.1,y)) x.2

theorem transfer_scalar (t c : ℝ) (n : ℕ) (f : State n → ℝ) (x : State n) :
    transfer t n (fun y => c * f y) x = c * transfer t n f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [transfer]
    rw [ih, ih]
    ring

theorem walsh_eigenvalue (t : ℝ) (n : ℕ) (s x : State n) :
    transfer t n (character n s) x = t ^ order n s * character n s x := by
  induction n with
  | zero => simp [transfer, order, character]
  | succ n ih =>
    obtain ⟨a,s⟩ := s
    obtain ⟨b,x⟩ := x
    simp only [transfer, character, order, transfer_scalar, ih, pow_add]
    cases a <;> cases b <;> simp [bit] <;> ring

-- The two entries enumerate the squared eigenvalues in the even/odd sectors.
def mass (q : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 =>
    let p := mass q n
    (p.1 + q*p.2, p.2 + q*p.1)

theorem parity_mass (q : ℝ) (n : ℕ) :
    2*(mass q n).1 = (1+q)^n+(1-q)^n ∧
    2*(mass q n).2 = (1+q)^n-(1-q)^n := by
  induction n with
  | zero => norm_num [mass]
  | succ n ih =>
    obtain ⟨h, j⟩ := ih
    simp only [mass, pow_succ]
    constructor <;> nlinarith [congrArg (fun x : ℝ => q*x) h,
      congrArg (fun x : ℝ => q*x) j]

end

def weight64 (k : Nat) := 81^k * 1681^(64-k)
def countBefore8 := ((List.range 4).map fun j => Nat.choose 64 (2*j)).sum
def before8 := ((List.range 4).map fun j => Nat.choose 64 (2*j) * weight64 (2*j)).sum
def total64 := ((List.range 33).map fun j => Nat.choose 64 (2*j) * weight64 (2*j)).sum
def retained (r : Nat) := before8 + (r-countBefore8)*weight64 8
theorem width_eight_exact :
    countBefore8 ≤ 1367660047 ∧
    1367660048 ≤ countBefore8 + Nat.choose 64 8 ∧
    100 * retained 1367660047 < 99 * total64 ∧
    99 * total64 ≤ 100 * retained 1367660048 := by native_decide

end HotrgSpectrum22
