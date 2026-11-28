import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace StraightColumn21
-- q=exp(2K), s=exp(2x), where x is the local field plus the incoming message.
-- In the half log-odds coordinate the exact one-site derivative is the
-- left side. This bounds it uniformly for all neighbour fields.
theorem slope (q s : ℝ) (hq : 1 ≤ q) (hs : 0 < s) :
    0 ≤ s*(q^2-1)/((q*s+1)*(s+q)) ∧
    s*(q^2-1)/((q*s+1)*(s+q)) ≤ (q-1)/(q+1) := by
  have hq' : 0 < q := by linarith
  have hp : 0 < (q*s+1)*(s+q) := by positivity
  constructor
  · exact div_nonneg (mul_nonneg hs.le (by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0≤q+1 by linarith)])) hp.le
  · apply (div_le_div_iff hp (show 0<q+1 by linarith)).2
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hq) hq'.le) (sq_nonneg (s-1))]
theorem memory (K t : ℝ) (ht : 0 ≤ t) (d : ℕ → ℝ) (initial : d 0 ≤ K)
    (step : ∀ k, d (k+1) ≤ t*d k) (m : ℕ) : d m ≤ K*t^m := by
  induction m with
  | zero => simpa using initial
  | succ m ih =>
    calc d (m+1) ≤ t*d m := step m
         _ ≤ t*(K*t^m) := mul_le_mul_of_nonneg_left ih ht
         _ = _ := by rw [pow_succ]; ring
open scoped BigOperators
theorem sumEnvelope {I : Type*} [Fintype I] (W V : I → ℝ) (B : ℝ)
    (lo : ∀ i, Real.exp (-B)*V i ≤ W i) (hi : ∀ i, W i ≤ Real.exp B*V i) :
    Real.exp (-B)*(∑ i,V i) ≤ ∑ i,W i ∧ ∑ i,W i ≤ Real.exp B*(∑ i,V i) := by
  constructor <;> rw [Finset.mul_sum]
  · exact Finset.sum_le_sum (fun i _ => lo i)
  · exact Finset.sum_le_sum (fun i _ => hi i)

-- Conditional path weights: summing an interior spin with local weights
-- l,r and appending a ferromagnetic edge with like/unlike weights q,1.
theorem pathMinor (a b c d l r q : ℝ) :
    (a*l*q+b*r)*(c*l+d*r*q)-(a*l+b*r*q)*(c*l*q+d*r)
    =(a*d-b*c)*l*r*(q^2-1) := by ring
noncomputable def F (q x : ℝ) :=
  (Real.log (q*Real.exp (2*x)+1)-Real.log (Real.exp (2*x)+q))/2
noncomputable def rate (q x : ℝ) :=
  let s := Real.exp (2*x)
  s*(q^2-1)/((q*s+1)*(s+q))
theorem diffF (q x : ℝ) (hq : 1≤q) : HasDerivAt (F q) (rate q x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 2*y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2:ℝ)
  have h2 := h1.exp
  have hu : 0<q*Real.exp (2*x)+1 := by positivity
  have hv : 0<Real.exp (2*x)+q := by positivity
  have H := ((((h2.const_mul q).add_const 1).log hu.ne').sub
    ((h2.add_const q).log hv.ne')).div_const 2
  convert H using 1
  dsimp [rate]
  field_simp [hu.ne',hv.ne']
  ring
theorem contractionOrdered (q a b : ℝ) (hq : 1≤q) (hab : a≤b) :
    |F q b-F q a| ≤ (q-1)/(q+1)*(b-a) := by
  apply norm_image_sub_le_of_norm_deriv_le_segment' (a := a) (b := b) (f' := rate q)
    (fun x _ => (diffF q x hq).hasDerivWithinAt) _ b ⟨hab,le_rfl⟩
  intro x _
  have h := slope q (Real.exp (2*x)) hq (Real.exp_pos _)
  change |Real.exp (2*x)*(q^2-1)/((q*Real.exp (2*x)+1)*(Real.exp (2*x)+q))| ≤ _
  rw [abs_of_nonneg h.1]
  exact h.2
end StraightColumn21


