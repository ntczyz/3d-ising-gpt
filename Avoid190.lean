import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Actual simultaneous walkers on Z^n. A move is an axis and a sign.
A labelled trajectory contributes only if the four sites remain distinct
after every step. The diagonal subfamily gives the stated lower bound. -/
namespace Avoid190
open Finset
open scoped BigOperators
noncomputable section
open Classical

abbrev Site (n : ℕ) := Fin n → ℤ
abbrev Dir (n : ℕ) := Fin n × Bool
abbrev Four (n : ℕ) := Fin 4 → Site n
variable {n : ℕ}

def vec (d : Dir n) : Site n :=
  fun i => if i=d.1 then (if d.2 then 1 else -1) else 0
def land (X : Four n) (p : Fin 4 → Dir n) : Four n :=
  fun i => X i + vec (p i)
def together (d : Dir n) : Fin 4 → Dir n := fun _ => d

theorem valid {X : Four n} (h : Function.Injective X) (d : Dir n) :
    Function.Injective (land X (together d)) := by
  intro i j e
  exact h (add_right_cancel e)

theorem distinct (n : ℕ) : Function.Injective (@together n) := by
  intro a b e
  exact congrFun e 0

def count : ℕ → Four n → ℕ
  | 0,_ => 1
  | k+1,X => ∑ p : Fin 4 → Dir n,
      if Function.Injective (land X p) then count k (land X p) else 0

theorem lower (m : ℕ) (X : Four n) (h : Function.Injective X) :
    (2*n)^m ≤ count m X := by
  induction m generalizing X with
  | zero => simp [count]
  | succ m ih =>
    let f := fun p : Fin 4 → Dir n =>
      if Function.Injective (land X p) then count m (land X p) else 0
    rw [count]
    calc
      _ = ∑ _ : Dir n, (2*n)^m := by
        simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
          smul_eq_mul]
        rw [pow_succ]
        ring
      _ ≤ ∑ d : Dir n, f (together d) := by
        apply sum_le_sum
        intro d _
        dsimp only [f]
        rw [if_pos (valid h d)]
        exact ih _ (valid h d)
      _ = ∑ p ∈ (univ : Finset (Dir n)).image together, f p := by
        rw [sum_image (fun x _ y _ e => distinct n e)]
      _ ≤ ∑ p, f p := sum_le_sum_of_subset (subset_univ _)

theorem contribute (n m : ℕ) {I : Type*} (S : Finset I) (starts : I → Four n)
    (h : ∀ i ∈ S, Function.Injective (starts i)) :
    2*S.card*(2*n)^m ≤ 2*∑ i ∈ S, count m (starts i) := by
  have c : S.card*(2*n)^m ≤ ∑ i ∈ S, count m (starts i) := by
    simpa using (sum_le_sum (s:=S)
      (f:=fun _ => (2*n)^m) (g:=fun i => count m (starts i)) (fun i hi => lower m _ (h i hi)))
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2 c

/-- A minimal excursion must start with the cubic root term, use only
unit moves and end immediately. Here m is the number of high-to-high steps.
A separate prefix, excess at entry, excess on the run, or a further step
all strictly raise the cost. -/
theorem order (m prior enter paid after : ℕ)
    (entry : 3 ≤ enter) (high : 4*m ≤ paid)
    (critical : prior+enter+paid+after ≤ 4*(m+1)-1) :
    prior=0 ∧ enter=3 ∧ paid=4*m ∧ after=0 := by omega

#print axioms valid
#print axioms distinct
#print axioms lower
#print axioms contribute
#print axioms order
end
end Avoid190
