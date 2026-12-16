import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Shell201
open Finset
open scoped BigOperators
noncomputable section
abbrev Site := ℤ × ℤ × ℤ
def seg (a : ℤ) (n : ℕ) := Finset.Icc (a-n) (a+n)
def ball (a : Site) (n : ℕ) :=
  seg a.1 n ×ˢ (seg a.2.1 n ×ˢ seg a.2.2 n)

theorem membership (a z : Site) (n : ℕ) : z ∈ ball a n ↔
    (a.1-n≤z.1 ∧ z.1≤a.1+n) ∧
    (a.2.1-n≤z.2.1 ∧ z.2.1≤a.2.1+n) ∧
    (a.2.2-n≤z.2.2 ∧ z.2.2≤a.2.2+n) := by simp [ball,seg]

theorem nested (a : Site) (n : ℕ) : ball a n ⊆ ball a (n+1) := by
  intro z hz
  rw [membership] at *
  omega

theorem cover {a z : Site} {R : ℕ} (hr : 1≤R) (ha : a∈ball (0,0,0) R)
    (hz : z∈ball (0,0,0) (2*R-1)) : z∈ball a (4*R-1) := by
  simp only [membership] at *
  omega

theorem size (a : Site) (n : ℕ) : (ball a n).card=(2*n+1)^3 := by
  have h (z : ℤ) : (seg z n).card = 2*n+1 := by
    rw [seg,Int.card_Icc,show z+(n:ℤ)+1-(z-n)=((2*n+1:ℕ):ℤ) by push_cast;ring]
    rfl
  rw [ball,card_product,card_product,h,h,h];ring

theorem per_shell (a : Site) (n : ℕ) :
    ((ball a (n+1) \ ball a n).card : ℝ)*(18/((n:ℝ)+2))^2 ≤ 24*18^2 := by
  have h := nested a n
  rw [card_sdiff h,Nat.cast_sub (card_le_card h),size,size]
  push_cast
  have p : 0<(n:ℝ)+2 := by positivity
  rw [div_pow,←mul_div_assoc,div_le_iff (pow_pos p 2)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

def Envelope (a : Site) (f : Site → ℝ) :=
  (∀ z,0≤f z) ∧ (∀ z,f z≤18^2) ∧
  (∀ n z,z∉ball a n → f z≤(18/((n:ℝ)+2))^2)

theorem shell_bound (a : Site) (f : Site → ℝ) (env : Envelope a f) (n : ℕ) :
    ∑ z ∈ ball a n,f z ≤ 24*18^2*((n:ℝ)+1) := by
  induction n with
  | zero =>
    have h := sum_le_sum (s:=ball a 0) (fun z _ => env.2.1 z)
    rw [sum_const,nsmul_eq_mul,size] at h
    norm_num at h ⊢
    linarith
  | succ n ih =>
    have h := sum_le_sum (s:=ball a (n+1) \ ball a n)
      (fun z hz => env.2.2 n z (mem_sdiff.mp hz).2)
    rw [sum_const,nsmul_eq_mul] at h
    rw [←sum_sdiff (nested a n),Nat.cast_succ]
    linarith only [ih,h.trans (per_shell a n)]

theorem local_sum (a : Site) (f : Site → ℝ) (env : Envelope a f)
    (R : ℕ) (hr : 1≤R) (ha : a∈ball (0,0,0) R) :
    (∑ z ∈ ball (0,0,0) (2*R-1),f z) ≤ 96*18^2*(R:ℝ) := by
  have sub : ball (0,0,0) (2*R-1) ⊆ ball a (4*R-1) := fun _ hz => cover hr ha hz
  have h := shell_bound a f env (4*R-1)
  rw [←sum_sdiff sub,Nat.cast_sub (by omega)] at h
  push_cast at h
  have p := sum_nonneg (s:=ball a (4*R-1) \ ball (0,0,0) (2*R-1)) (fun z _ => env.1 z)
  linarith only [p,h]

#print axioms size
#print axioms cover
#print axioms per_shell
#print axioms local_sum
end
end Shell201
