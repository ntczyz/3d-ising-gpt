import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

namespace WalshKernel115

def weight (q : ℝ) (x y : Bool) : ℝ := if x=y then 1 else q
def phase (mark x : Bool) : ℝ := if mark && x then -1 else 1

theorem bit_eigen (q : ℝ) (mark x : Bool) :
    weight q x false * phase mark false + weight q x true * phase mark true =
      (if mark then 1-q else 1+q) * phase mark x := by
  cases mark <;> cases x <;> simp [weight,phase] <;> ring

-- First component of each pair marks a Fourier site, second gives the input spin.
def evalChar (q : ℝ) : List (Bool × Bool) → ℝ
  | [] => 1
  | (m,x)::r => weight q x false * (phase m false * evalChar q r)
    + weight q x true * (phase m true * evalChar q r)
def character : List (Bool × Bool) → ℝ
  | [] => 1
  | (m,x)::r => phase m x * character r
def marked : List (Bool × Bool) → Nat
  | [] => 0
  | (m,_)::r => (if m then 1 else 0) + marked r
def unmarked : List (Bool × Bool) → Nat
  | [] => 0
  | (m,_)::r => (if m then 0 else 1) + unmarked r

theorem diagonal (q : ℝ) (l : List (Bool × Bool)) :
    evalChar q l = (1-q)^marked l * (1+q)^unmarked l * character l := by
  induction l with
  | nil => simp [evalChar,marked,unmarked,character]
  | cons hd r ih =>
    obtain ⟨m,x⟩ := hd
    simp only [evalChar,← mul_assoc,← add_mul,bit_eigen,ih]
    cases m <;> simp [marked,unmarked,character,pow_add] <;> ring
end WalshKernel115
