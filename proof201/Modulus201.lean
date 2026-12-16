import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Modulus201
noncomputable section

theorem fourier_split (L f g : ℝ) (a : f≤3/4*L^5) (b : g≤1/4*L^5) : f+g≤L^5 := by
  linarith only [a,b]

/-- The hypotheses are the MMS lower estimate on the double sum and the
infrared estimate on the same double sum (including diagonal sites). -/
theorem pointwise (n : ℕ) (x v K : ℝ) (be : 1/6≤K)
    (lo : ((n/3+1:ℕ):ℝ)^6*x≤v) (hi : K*v≤((n/3+1:ℕ):ℝ)^5) :
    x≤18/(1+(n:ℝ)) := by
  let l : ℝ := ((n/3+1:ℕ):ℝ)
  have pos : 0<l := by dsimp only [l]; positivity
  have h : 1+(n:ℝ)≤3*l := by dsimp only [l];exact_mod_cast (by omega : 1+n≤3*(n/3+1))
  have a : v≤6*l^5 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0<K)
    have r := mul_le_mul_of_nonneg_right be (pow_nonneg pos.le 5)
    change K*v≤l^5 at hi
    linarith only [hi,r]
  have b : x≤6/l := by
    rw [le_div_iff pos]
    apply le_of_mul_le_mul_left _ (pow_pos pos 5)
    change l^6*x≤v at lo
    linarith only [lo,a]
  apply b.trans
  rw [div_le_div_iff pos (by positivity)]
  linarith only [h]

theorem gap_parameters (f d : ℝ → ℝ) (a b C : ℝ) (h : a<b)
    (hf : ∀ x,HasDerivAt f (d x) x)
    (bound : ∀ x ∈ Set.Ioo a b,d x≤C) : f b - f a ≤ C*(b-a) := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f d h
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  rw [←div_le_iff (sub_pos.mpr h),←e]
  exact bound x hx

theorem explicit (r : ℕ) (x y a b : ℝ) (h : a<b)
    (bd : y-x≤1) (ir : y-x≤18/(1+(r:ℝ)))
    (loc : ∀ R : ℕ,1≤R → r≤R → y-x≤108/(R:ℝ)+186624*R*(b-a)) :
    y-x≤9100*Real.sqrt (b-a) := by
  let s := Real.sqrt (b-a)
  have ps : 0<s := Real.sqrt_pos_of_pos (sub_pos.mpr h)
  have es : s^2=b-a := Real.sq_sqrt (sub_nonneg.mpr h.le)
  change y-x≤9100*s
  by_cases done : 1≤9100*s
  · exact bd.trans done
  let R := ⌈1/(42*s)⌉₊
  have pp : 0<42*s := by positivity
  have hr : 1≤R := Nat.ceil_pos.mpr (by positivity)
  have pr : 0<(R:ℝ) := by positivity
  have low : 1≤(R:ℝ)*(42*s) := (div_le_iff pp).mp (Nat.le_ceil _)
  have high : (R:ℝ)*s ≤ 1/42+1/9100 := by
    have v : (R:ℝ)<1/(42*s)+1 := Nat.ceil_lt_add_one (by positivity)
    have q : (R:ℝ)-1<1/(42*s) := by linarith only [v]
    have m := (lt_div_iff pp).mp q
    linarith only [m,done]
  by_cases a1 : r≤R
  · have j : 108/(R:ℝ)≤4536*s := by
      rw [div_le_iff pr]
      linarith only [low]
    have k := loc R hr a1
    rw [←es] at k
    linarith only [j,k,mul_le_mul_of_nonneg_right high ps.le,ps]
  · have q : (R:ℝ)≤1+r := by
      have v : (R:ℝ)≤r := by exact_mod_cast (by omega : R≤r)
      linarith
    apply ir.trans
    rw [div_le_iff (by positivity)]
    have e := mul_le_mul_of_nonneg_right q pp.le
    linarith only [low,e]

#print axioms fourier_split
#print axioms pointwise
#print axioms gap_parameters
#print axioms explicit
end
end Modulus201
