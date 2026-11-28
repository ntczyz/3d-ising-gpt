import FormalDistance105
namespace LogSplit105
open Radial105 Filter BigOperators
noncomputable section

theorem error (a : ℕ → ℝ) (A ε : ℝ) (hε : 0<ε)
    (amp : Tendsto (fun n : ℕ => (n:ℝ)*a n) atTop (nhds A)) :
    ∃ E : ℝ,0≤E ∧ ∀ t:ℝ,0<t → |value a (ray t)-A*t| ≤ E+ε*t := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (amp.eventually (Metric.ball_mem_nhds A hε))
  let b := fun n : ℕ => a (n+1)-A/((n:ℝ)+1)
  let err := fun n : ℕ => if n∈Finset.range M then |b n| else 0
  have es : HasSum err (∑ i∈Finset.range M,err i) := hasSum_sum_of_ne_finset_zero (fun n h => by simp only [err,if_neg h])
  have epos (i : ℕ) : 0≤err i := by dsimp [err]; split_ifs <;> positivity
  refine ⟨|a 0|+∑ i∈Finset.range M,err i,add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun i _ => epos i)),?_⟩
  intro t ht
  let z := ray t
  let h := fun n : ℕ => z^(n+1)/((n:ℝ)+1)
  let f := fun n : ℕ => b n*z^(n+1)
  have H : HasSum h t := harmonic _ ht
  have z0 := (ray_range ht).1.le
  have sm (n : ℕ) : z^n≤1 := pow_le_one n z0 (ray_range ht).2.le
  have cap (n : ℕ) : ‖f n‖≤err n+ε*h n := by
    change ‖b n*z^(n+1)‖≤_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg z0 _)]
    by_cases hn : n∈Finset.range M
    · have v := mul_le_mul_of_nonneg_left (sm (n+1)) (abs_nonneg (b n))
      have h0 : 0≤h n := div_nonneg (pow_nonneg z0 _) (by positivity)
      simp only [err,if_pos hn]
      linarith [mul_nonneg hε.le h0]
    · have v := hM (n+1) (by simp at hn; omega)
      change dist ((↑(n+1:ℕ):ℝ)*a (n+1)) A<ε at v
      rw [Real.dist_eq,Nat.cast_succ] at v
      have bn : |b n| ≤ ε/((n:ℝ)+1) := by
        apply (le_div_iff (by positivity)).2
        rw [←abs_of_pos (show 0<(n:ℝ)+1 by positivity),←abs_mul]
        dsimp only [b]

        convert v.le using 2
        field_simp; ring
      simp only [err,if_neg hn,zero_add]
      dsimp only [h]
      convert mul_le_mul_of_nonneg_right bn (pow_nonneg z0 (n+1)) using 1
      ring
  have g := es.add (H.mul_left ε)
  have fs := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) cap g.summable
  have fsum := fs.of_norm.hasSum
  have comb := fsum.add (H.mul_left A)
  have eq (n : ℕ) : f n + A*h n=a (n+1)*z^(n+1) := by dsimp only [f,h,b]; ring
  simp only [eq] at comb
  have total : value a z=a 0+((∑' i,f i)+A*t) := by
    have summ := (summable_nat_add_iff (f:=fun n => a n*z^n) 1).mp comb.summable
    rw [value,←sum_add_tsum_nat_add 1 summ,comb.tsum_eq]; simp
  have count := (norm_tsum_le_tsum_norm fs).trans (tsum_le_tsum cap fs g.summable)
  rw [g.tsum_eq,Real.norm_eq_abs] at count
  rw [total,show a 0+((∑' i,f i)+A*t)-A*t=a 0+∑' i,f i by ring]
  exact (abs_add _ _).trans (by linarith)

theorem amplitude (a : ℕ → ℝ) (A : ℝ)
    (amp : Tendsto (fun n : ℕ => (n:ℝ)*a n) atTop (nhds A)) :
    Tendsto (fun t => value a (ray t)/t) atTop (nhds A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨E,_,bound⟩ := error a A (ε/2) (by linarith) amp
  filter_upwards [eventually_gt_atTop (max 0 (E/(ε/2)))] with t ht
  have tp : 0<t := (le_max_left _ _).trans_lt ht
  have ee := (div_lt_iff (show 0<ε/2 by linarith)).mp ((le_max_right _ _).trans_lt ht)
  rw [Real.dist_eq,show value a (ray t)/t-A=(value a (ray t)-A*t)/t by field_simp; ring,abs_div,abs_of_pos tp]
  apply (div_lt_iff tp).2
  linarith [bound t tp]

theorem physical_amplitude (a : ℕ → ℝ) (ρ A : ℝ)
    (amp : Tendsto (fun n : ℕ => (n:ℝ)*(ρ^n*a n)) atTop (nhds A)) :
    Tendsto (fun t => value a (ρ*ray t)/t) atTop (nhds A) := by
  apply (amplitude (fun n => ρ^n*a n) A amp).congr
  intro t
  congr 1
  apply tsum_congr
  intro n
  rw [mul_pow]; ring

def candidate (q : ℝ) (n : ℕ) := q^n/((n:ℝ)+1)

theorem candidate_amp (q : ℝ) (hq : q≠0) :
    Tendsto (fun n : ℕ => (n:ℝ)*((q⁻¹)^n*candidate q n)) atTop (nhds 1) := by
  have cv := tendsto_inverse_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have one := (tendsto_const_nhds (x:=(1:ℝ))).sub cv
  rw [sub_zero] at one
  apply one.congr
  intro n
  change 1-((n+1:ℕ):ℝ)⁻¹=_
  rw [Nat.cast_succ,candidate,inv_pow]
  field_simp

theorem candidate_step (q : ℝ) (n : ℕ) :
    ((n:ℝ)+2)*candidate q (n+1)=q*((n:ℝ)+1)*candidate q n := by
  simp only [candidate,Nat.cast_succ,pow_succ]
  field_simp; ring

theorem candidate_closed (q x : ℝ) (hx : 0<q*x) (h1 : q*x<1) :
    value (candidate q) x= -Real.log (1-q*x)/(q*x) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (show |q*x|<1 by rwa [abs_of_pos hx])
  have s := h.div_const (q*x)
  apply HasSum.tsum_eq
  apply HasSum.congr_fun s
  intro n
  simp only [candidate,pow_succ,mul_pow]
  field_simp [hx.ne']; ring

/-- Coefficients of (1-qX)(XG)'=1 are exactly the preceding recurrence. -/
theorem differential (q : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*candidate q n -
      (if n=0 then 0 else q*(n:ℝ)*candidate q (n-1)) = if n=0 then 1 else 0 := by
  cases n with
  | zero => simp [candidate]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero _),if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one,Nat.cast_succ]
    linarith only [candidate_step q n]

theorem residual (a : ℕ → ℝ) (ρ A : ℝ) (hρ : ρ≠0)
    (amp : Tendsto (fun n : ℕ => (n:ℝ)*(ρ^n*a n)) atTop (nhds A)) :
    let b := fun n => a n-A*candidate ρ⁻¹ n
    Tendsto (fun n : ℕ => (n:ℝ)*(ρ^n*b n)) atTop (nhds 0) ∧
    Tendsto (fun t => value b (ρ*ray t)/t) atTop (nhds 0) := by
  let b := fun n => a n-A*candidate ρ⁻¹ n
  have modl := candidate_amp ρ⁻¹ (inv_ne_zero hρ)
  simp only [inv_inv] at modl
  have zero : Tendsto (fun n : ℕ => (n:ℝ)*(ρ^n*b n)) atTop (nhds 0) := by
    have z := amp.sub (modl.const_mul A)
    simp only [mul_one,sub_self] at z
    exact z.congr (fun n => by dsimp [b]; ring)
  exact ⟨zero,physical_amplitude b ρ 0 zero⟩

end
end LogSplit105
#print axioms LogSplit105.physical_amplitude
#print axioms LogSplit105.differential




