import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace Recover176
open Set
noncomputable section

def wt (d s : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => wt d s j * (1 - (s:ℝ)/((d:ℝ)*(j+1)))

def gap (d s j : ℕ) (x : ℝ) := wt d s j * (1-x^d)^j

def lo (d s : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | j+1 => fun x => lo d s j x + x^d * gap d s j x

def hi (d s j : ℕ) (x : ℝ) := lo d s j x + gap d s j x

theorem wt_bound {d s : ℕ} (hd : 0 < d) (hs : s ≤ d) (j : ℕ) :
    0 ≤ wt d s j ∧ wt d s j ≤ 1 := by
  induction j with
  | zero => simp [wt]
  | succ j ih =>
    rw [wt]
    have p : (0:ℝ)<d := by exact_mod_cast hd
    have u : (s:ℝ) ≤ (d:ℝ)*(j+1) :=
      (Nat.cast_le.mpr hs).trans (le_mul_of_one_le_right p.le
        (le_add_of_nonneg_left (Nat.cast_nonneg j)))
    exact ⟨mul_nonneg ih.1 (sub_nonneg.mpr ((div_le_one (by positivity)).mpr u)),
      (mul_le_of_le_one_right ih.1 (sub_le_self _ (by positivity))).trans ih.2⟩

theorem power_step (x : ℝ) (hx : 0 < x) (d : ℕ) :
    HasDerivAt (fun y : ℝ => y^d) ((d:ℝ)*x^d/x) x := by
  convert (hasDerivAt_id' x).pow d using 1
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.succ_sub_one, mul_one,pow_succ]
    field_simp
    ring

theorem lo_deriv {d s : ℕ} (hd : 0 < d) (j : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (lo d s (j+1))
      (((s:ℝ) * lo d s (j+1) x +
        ((d:ℝ)*(j+1)-s)*x^d*gap d s j x)/x) x := by
  induction j with
  | zero =>
    simpa only [lo,gap,wt,pow_zero,mul_one,zero_add,Nat.cast_zero,sub_mul,
      add_sub_cancel] using power_step x hx d
  | succ j ih =>
    have h := (power_step x hx d).const_sub 1
    have y := (h.pow (j+1)).const_mul (wt d s (j+1))
    have step := ih.add ((power_step x hx d).mul y)
    change HasDerivAt (fun y => lo d s (j+1) y + y^d * gap d s (j+1) y) _ x
    convert step using 1
    simp only [lo,gap,wt,Nat.cast_succ,Nat.succ_sub_one]
    field_simp
    ring

theorem hi_deriv {d s : ℕ} (hd : 0 < d) (j : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (hi d s (j+1)) ((s:ℝ)*lo d s (j+1) x/x) x := by
  have h := (power_step x hx d).const_sub 1
  have y := (h.pow (j+1)).const_mul (wt d s (j+1))
  have step := (lo_deriv (s:=s) hd j x hx).add y
  change HasDerivAt (fun y => lo d s (j+1) y + gap d s (j+1) y) _ x
  convert step using 1
  simp only [gap,wt,Nat.cast_succ,Nat.succ_sub_one]
  field_simp
  ring

theorem ratio_deriv {f : ℝ → ℝ} {x t : ℝ} (hx : 0<x) (s : ℕ)
    (h : HasDerivAt f (((s:ℝ)*f x + t)/x) x) :
    HasDerivAt (fun u => f u / u^s) (t / (x*x^s)) x := by
  convert h.div (power_step x hx s) (pow_pos hx _).ne' using 1
  field_simp
  ring

#print axioms wt_bound
#print axioms lo_deriv
#print axioms hi_deriv
#print axioms ratio_deriv
end
end Recover176
