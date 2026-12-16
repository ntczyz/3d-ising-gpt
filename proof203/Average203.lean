import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Average203
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I]
abbrev F (I : Type*) := Finset I → ℝ

/-- Independent Bernoulli selection. No independence between the sets of
edges activated at different locations is needed. -/
def avg : List I → ℝ → F I → Finset I → ℝ
  | [], _, f, s => f s
  | i::L, u, f, s => (1-u)*avg L u f s + u*avg L u f (insert i s)

def total : List I → (I → F I) → F I
  | [], _, _ => 0
  | i::L, C, s => C i s + total L C s

variable (L : List I) (u : ℝ) (s : Finset I) (f g : F I)

theorem insert_avg (i : I) :
    avg L u f (insert i s) = avg L u (fun b => f (insert i b)) s := by
  induction L generalizing s with
  | nil => rfl
  | cons j L ih =>
    have c : insert j (insert i s)=insert i (insert j s) := by ext b;simp [or_left_comm]
    rw [avg,avg,c,ih,ih]

theorem empty_prob : avg L 0 f s=f s := by
  induction L generalizing s with
  | nil => rfl
  | cons i L ih => simp [avg,ih]

theorem avg_const (v : ℝ) : avg L u (fun _ => v) s=v := by
  induction L generalizing s with
  | nil => rfl
  | cons i L ih => rw [avg,ih,ih];ring

theorem avg_add :
    avg L u (fun b => f b+g b) s=avg L u f s+avg L u g s := by
  induction L generalizing s with
  | nil => rfl
  | cons i L ih => rw [avg,avg,avg,ih,ih];ring

theorem avg_scale (a : ℝ) :
    avg L u (fun b => a*f b) s=a*avg L u f s := by
  induction L generalizing s with
  | nil => rfl
  | cons i L ih => rw [avg,avg,ih,ih];ring

theorem avg_sub :
    avg L u (fun b => f b-g b) s=avg L u f s-avg L u g s := by
  have h := avg_add L u s f (fun b => (-1)*g b)
  rw [avg_scale] at h
  simpa only [neg_one_mul,sub_eq_add_neg] using h

theorem avg_mono (hu : 0≤u) (hu' : u≤1) (h : ∀ b,f b≤g b) :
    avg L u f s ≤ avg L u g s := by
  induction L generalizing s with
  | nil => exact h s
  | cons i L ih =>
    rw [avg,avg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih s) (sub_nonneg.mpr hu'))
      (mul_le_mul_of_nonneg_left (ih (insert i s)) hu)

/-- Jensen for log, stated with any available positive upper bound. -/
theorem avg_log (hu : 0≤u) (hu' : u≤1) (p : ∀ b,0<f b)
    (r : ℝ) (hr : 0<r) (up : avg L u f s ≤ r) :
    avg L u (fun b => Real.log (f b)) s ≤ Real.log r := by
  have pt (b : Finset I) : Real.log (f b) ≤ Real.log r + r⁻¹*(f b-r) := by
    have l := Real.log_le_sub_one_of_pos (div_pos (p b) hr)
    rw [Real.log_div (p b).ne' hr.ne',div_eq_mul_inv] at l
    linarith only [l,inv_mul_cancel hr.ne']
  have av := avg_mono L u s _ _ hu hu' pt
  rw [avg_add,avg_scale,avg_sub,avg_const,avg_const] at av
  have q := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le) (sub_nonpos.mpr up)
  linarith only [q,av]

#print axioms insert_avg
#print axioms avg_mono
#print axioms avg_log
end
end Average203
