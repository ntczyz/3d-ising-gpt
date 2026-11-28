import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RootBound129
noncomputable section
open scoped BigOperators
variable {R : Type}
structure Split (R : Type) where
  volume : R → Nat
  cuts : R → List (R × R)
  preserve : ∀ s p, p ∈ cuts s → volume p.1 + volume p.2 = volume s

def step (B : Split R) (f : R → ℝ) (s : R) :=
  Real.sqrt (((B.cuts s).map fun p => f p.1 * f p.2).sum)

theorem sum_le {T : Type} (l : List T) (f g : T → ℝ) (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih => simpa using add_le_add (h i (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem sum_scale {T : Type} (l : List T) (f : T → ℝ) (c : ℝ) :
    (l.map fun i => c*f i).sum=c*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,mul_add]

def Bound (B : Split R) (c : ℝ) (f g : R → ℝ) : Prop := ∀ s, f s ≤ c^(B.volume s)*g s

theorem once (B : Split R) (c : ℝ) (hc : 0≤c) (f g : R → ℝ)
    (hf : ∀ s,0≤f s) (hg : ∀ s,0≤g s) (h : Bound B c f g) :
    Bound B (Real.sqrt c) (step B f) (step B g) := by
  intro s
  have cmp (p : R × R) (hp : p ∈ B.cuts s) :
      f p.1*f p.2 ≤ c^B.volume s*(g p.1*g p.2) := by
    calc
      _ ≤ (c^B.volume p.1*g p.1)*(c^B.volume p.2*g p.2) :=
        mul_le_mul (h _) (h _) (hf _) (mul_nonneg (pow_nonneg hc _) (hg _))
      _ = c^(B.volume p.1+B.volume p.2)*(g p.1*g p.2) := by rw [pow_add]; ring
      _ = _ := by rw [B.preserve s p hp]
  have cmp' := Real.sqrt_le_sqrt (sum_le (B.cuts s) _ _ cmp)
  have sqrtpow (n : Nat) : Real.sqrt (c^n)=(Real.sqrt c)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,Real.sqrt_mul (pow_nonneg hc _),ih]
  rw [sum_scale,Real.sqrt_mul (pow_nonneg hc _),sqrtpow] at cmp'
  exact cmp'

def roots : Nat → ℝ → ℝ
| 0,c => c
| n+1,c => Real.sqrt (roots n c)

def iterate (B : Split R) : Nat → (R → ℝ) → R → ℝ
| 0,f => f
| n+1,f => step B (iterate B n f)

theorem iterate_nonneg (B : Split R) (n) (f : R → ℝ) (hf : ∀ s,0≤f s) (s : R) :
    0 ≤ iterate B n f s := by cases n with
  | zero => exact hf _
  | succ n => exact Real.sqrt_nonneg _

theorem all_depths (B : Split R) (n) (c : ℝ) (hc : 0≤c) (f g : R → ℝ)
    (hf : ∀ s,0≤f s) (hg : ∀ s,0≤g s) (h : Bound B c f g) :
    Bound B (roots n c) (iterate B n f) (iterate B n g) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have hn : 0≤roots n c := by cases n with
      | zero => exact hc
      | succ k => exact Real.sqrt_nonneg _
    exact once B _ hn _ _ (iterate_nonneg B n f hf) (iterate_nonneg B n g hg) ih

theorem power_roots (c : ℝ) (hc : 0≤c) (n) : (roots n c)^(2^n)=c := by
  induction n with
  | zero => simp [roots]
  | succ n ih =>
    have hn : 0≤roots n c := by cases n with
      | zero => exact hc
      | succ k => exact Real.sqrt_nonneg _
    rw [roots,pow_succ, Nat.mul_comm, pow_mul, Real.sq_sqrt hn,ih]
end
end RootBound129


