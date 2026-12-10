import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace LogMoment147
open Filter
open scoped BigOperators

/-- Clipping the first two terms makes the reference sequence antitone everywhere. -/
noncomputable def refTerm (p n : ℕ) : ℝ :=
  let x := ((max n 2 : ℕ) : ℝ)
  (x * (Real.log x)^p)⁻¹

theorem log_series (p : ℕ) : Summable (refTerm p) ↔ 1 < p := by
  have pos (n : ℕ) : (1:ℝ) < (max n 2 : ℕ) := by exact_mod_cast (by omega : 1 < max n 2)
  have hpos (n : ℕ) : 0 ≤ refTerm p n := by
    dsimp [refTerm]
    exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_pos (pos n)).le _))
  have mono {i j : ℕ} (_ : 0<i) (h : i≤j) : refTerm p j ≤ refTerm p i := by
    dsimp [refTerm]
    have e : ((max i 2:ℕ):ℝ) ≤ (max j 2:ℕ) := by exact_mod_cast max_le_max h (le_refl 2)
    apply inv_le_inv_of_le (mul_pos ((by norm_num : (0:ℝ)<1).trans (pos i)) (pow_pos (Real.log_pos (pos i)) p))
    exact mul_le_mul e (pow_le_pow_left (Real.log_pos (pos i)).le
      (Real.log_le_log ((by norm_num : (0:ℝ)<1).trans (pos i)) e) _) (pow_nonneg (Real.log_pos (pos i)).le _) (Nat.cast_nonneg _)
  rw [←summable_condensed_iff_of_nonneg hpos @mono]
  have ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  let c := (Real.log 2 ^ p)⁻¹
  have nz : c ≠ 0 := inv_ne_zero (pow_ne_zero _ ne)
  have tail : ∀ k : ℕ, (2:ℝ)^(k+1)*refTerm p (2^(k+1)) = c * (((k+1:ℕ):ℝ)^p)⁻¹ := by
    intro k
    have hk : 2 ≤ 2^(k+1) := by rw [pow_succ]; have : 1 ≤ 2^k := Nat.one_le_two_pow; omega
    simp only [refTerm,max_eq_left hk,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,c,mul_pow,
      mul_inv_rev, Nat.cast_add,Nat.cast_one]
    field_simp; ring
  rw [←summable_nat_add_iff 1]
  simp_rw [tail]
  rw [summable_mul_left_iff nz]
  exact (summable_nat_add_iff (f:=fun n : ℕ => ((n:ℝ)^p)⁻¹) 1).trans Real.summable_nat_pow_inv

noncomputable def harm : ℕ → ℝ
  | 0 => 0
  | n+1 => harm n + ((n:ℝ)+1)⁻¹

theorem log_harm (n : ℕ) : Real.log ((n:ℝ)+1) ≤ harm n := by
  induction n with
  | zero => simp [harm]
  | succ n ih =>
    rw [harm,Nat.cast_succ]
    have pos : 0 < (n:ℝ)+1 := by positivity
    have e : (n:ℝ)+1+1 = ((n:ℝ)+1)*(1+((n:ℝ)+1)⁻¹) := by field_simp
    rw [e,Real.log_mul pos.ne' (by positivity)]
    exact add_le_add ih (by linarith only [Real.log_le_sub_one_of_pos (by positivity : 0<1+((n:ℝ)+1)⁻¹)])

/-- The physical input consists only of two eventual pointwise inequalities.
    No monotonicity or asymptotic equivalence of the physical sequence is assumed. -/
theorem moments (b : ℕ → ℝ) (l h : ℝ) (hl : 0 < l)
    (bounds : ∀ᶠ n : ℕ in atTop,
      l / ((n:ℝ)*Real.log n)^2 ≤ b n ∧ b n ≤ h / ((n:ℝ)*Real.log n)^2) :
    Summable (fun n : ℕ => (n:ℝ)*b n) ∧
    ¬Summable (fun n : ℕ => (n:ℝ)*b n*Real.log n) ∧
    ¬Summable (fun n : ℕ => (n:ℝ)*b n*harm n) := by
  have hh := (log_series 2).2 (by decide)
  have bad : ¬Summable (refTerm 1) := fun e => (by decide : ¬1<1) ((log_series 1).1 e)
  have est : ∀ᶠ n : ℕ in atTop,
      0 ≤ (n:ℝ)*b n ∧ (n:ℝ)*b n ≤ h*refTerm 2 n ∧
      l*refTerm 1 n ≤ (n:ℝ)*b n*Real.log n ∧
      (n:ℝ)*b n*Real.log n ≤ (n:ℝ)*b n*harm n := by
    filter_upwards [bounds,eventually_ge_atTop 2] with n hn h2
    have npos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have n1 : 1<(n:ℝ) := by exact_mod_cast (by omega : 1<n)
    have lp := Real.log_pos n1
    have lower := mul_le_mul_of_nonneg_left hn.1 npos.le
    have upper := mul_le_mul_of_nonneg_left hn.2 npos.le
    have non : 0≤(n:ℝ)*b n := mul_nonneg npos.le ((div_nonneg hl.le (sq_nonneg _)).trans hn.1)
    refine ⟨non,?_,?_,?_⟩
    · apply upper.trans_eq
      simp only [refTerm,max_eq_left h2]
      field_simp [npos.ne',lp.ne']; ring
    · apply le_trans _ (mul_le_mul_of_nonneg_right lower lp.le)
      apply le_of_eq
      simp only [refTerm,max_eq_left h2,pow_one]
      field_simp [npos.ne',lp.ne']; ring
    · apply mul_le_mul_of_nonneg_left _ non
      exact (Real.log_le_log npos (by linarith : (n:ℝ)≤(n:ℝ)+1)).trans (log_harm n)
  have first : Summable (fun n : ℕ => (n:ℝ)*b n) := by
    apply Summable.of_norm_bounded_eventually_nat _ (hh.mul_left h)
    filter_upwards [est] with n hn
    simpa only [Real.norm_eq_abs,abs_of_nonneg hn.1] using hn.2.1
  have badScaled : ¬Summable (fun n => l*refTerm 1 n) := fun s => bad ((summable_mul_left_iff hl.ne').1 s)
  have posModel (n : ℕ) : 0 ≤ l*refTerm 1 n := by
    have x : (1:ℝ)<(max n 2:ℕ) := by exact_mod_cast (by omega : 1<max n 2)
    exact mul_nonneg hl.le (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.log_pos x).le _)))
  refine ⟨first,?_,?_⟩ <;> intro hs <;> apply badScaled <;> apply Summable.of_norm_bounded_eventually_nat _ hs
  · filter_upwards [est] with n hn
    simpa only [Real.norm_eq_abs,abs_of_nonneg (posModel n)] using hn.2.2.1
  · filter_upwards [est] with n hn
    simpa only [Real.norm_eq_abs,abs_of_nonneg (posModel n)] using hn.2.2.1.trans hn.2.2.2

theorem exp_deficit (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ 2*(1-Real.exp (-x)) := by
  have pos : 0<x+1 := by linarith
  have h := inv_le_inv_of_le pos (Real.add_one_le_exp x)
  rw [Real.exp_neg]
  have hx := mul_nonneg h0 (sub_nonneg.mpr h1)
  have lo : x ≤ 2*(1-(x+1)⁻¹) := by
    apply (le_of_mul_le_mul_right _ pos)
    field_simp [pos.ne']; nlinarith
  linarith

/-- Directly for the positive Dirichlet series. On every sufficiently near
    boundary step, the difference quotient exceeds each prescribed constant. -/
theorem dirichlet_slope (d w : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (hw : ∀ n, 0 ≤ w n)
    (total : Summable d) (bad : ¬Summable (fun n => d n*w n)) (L : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s → s ≤ c →
      L*s < (∑' n, d n) - ∑' n, d n*Real.exp (-(s*w n)) := by
  have unb : ∃ N : ℕ, 2*L < ∑ n ∈ Finset.range N, d n*w n := by
    by_contra! he
    exact bad (summable_of_sum_range_le (fun n => mul_nonneg (hd n) (hw n)) he)
  obtain ⟨N,hN⟩ := unb
  let B := (∑ n ∈ Finset.range N, w n)+1
  have pos : 0<B := by dsimp [B]; linarith [Finset.sum_nonneg (s:=Finset.range N) (fun i _ => hw i)]
  refine ⟨B⁻¹,inv_pos.mpr pos,?_⟩
  intro s hs sc
  let f := fun n => d n*Real.exp (-(s*w n))
  have le_d (n : ℕ) : f n ≤ d n := by
    apply mul_le_of_le_one_right (hd n)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le (hw n)))
  have sf : Summable f := total.of_nonneg_of_le (fun n => mul_nonneg (hd n) (Real.exp_pos _).le) le_d
  have diff := total.sub sf
  have row (n : ℕ) (hn : n ∈ Finset.range N) : s*(d n*w n) ≤ 2*(d n-f n) := by
    have wb : w n ≤ B := by
      have bound := Finset.single_le_sum (f:=w) (fun i _ => hw i) hn
      dsimp [B]; linarith
    have ub : s*w n ≤ 1 := (mul_le_mul sc wb (hw n) (inv_pos.mpr pos).le).trans (by rw [inv_mul_cancel pos.ne'])
    have loc := mul_le_mul_of_nonneg_left (exp_deficit _ (mul_nonneg hs.le (hw n)) ub) (hd n)
    dsimp [f]; linarith only [loc]
  have fin := Finset.sum_le_sum row
  rw [←Finset.mul_sum,←Finset.mul_sum] at fin
  have cap := sum_le_tsum (Finset.range N) (fun n _ => sub_nonneg.mpr (le_d n)) diff
  have cap' : (∑ n ∈ Finset.range N, (d n-f n)) ≤ (∑' n, d n) - ∑' n, f n := by
    simpa only [Pi.sub_apply] using cap.trans_eq (tsum_sub total sf)
  have gap := mul_lt_mul_of_pos_left hN hs
  change L*s < (∑' n, d n) - ∑' n, f n
  linarith only [fin,cap',gap]

#print axioms log_series
#print axioms log_harm
#print axioms moments
#print axioms dirichlet_slope
end LogMoment147
