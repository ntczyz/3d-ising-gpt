import Double105
import Interval105
namespace GibbsMono105
open GraphSources105 Double105 BigOperators
noncomputable section
variable {V W I : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [DecidableEq I]

def corr (E : Finset I) (a b : I → V) (K : ℝ) (p : V → ℕ) :=
  gibbs E a b K p / gibbs E a b K (fun _ => 0)

theorem vacuum (E : Finset I) (a b : I → V) (K : ℝ) : 0<gibbs E a b K (fun _ => 0) := by
  simp only [gibbs,chi,pow_zero,Finset.prod_const_one,one_mul]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem bounds (E : Finset I) (a b : I → V) (K : ℝ) (hk : 0≤K) (p : V → ℕ) :
    0≤corr E a b K p ∧ corr E a b K p≤1 := by
  refine ⟨div_nonneg (positive _ _ _ K p hk) (vacuum _ _ _ _).le,(div_le_one (vacuum _ _ _ _)).2 ?_⟩
  apply Finset.sum_le_sum
  intro σ _
  simp only [chi,pow_zero,Finset.prod_const_one,one_mul]
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  exact (le_abs_self _).trans_eq (chi_abs p σ)

theorem insert_weight (E : Finset I) (a b : I → V) (K : ℝ) (p : V → ℕ) (e : I) (he : e∉E) :
    gibbs (insert e E) a b K p = Real.cosh K * (gibbs E a b K p +
      Real.tanh K*gibbs E a b K (fun v => p v+ends (a e) (b e) v)) := by
  unfold gibbs
  simp only [Finset.sum_insert he,mul_add,Real.exp_add,physical_bond,chi_mul,one_edge,
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  ring

theorem insert_le (E : Finset I) (a b : I → V) (K : ℝ) (hk : 0≤K) (p : V → ℕ) (e : I) (he : e∉E) :
    corr E a b K p ≤ corr (insert e E) a b K p := by
  unfold corr
  apply (div_le_div_iff (vacuum _ _ _ _) (vacuum _ _ _ _)).2
  rw [insert_weight _ _ _ _ _ _ he,insert_weight _ _ _ _ _ _ he]
  simp only [zero_add]
  have q := covariance E a b K hk p (ends (a e) (b e))
  have hu : 0≤Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq]
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)) (Real.cosh_pos _).le
  have hh := mul_le_mul_of_nonneg_left q (mul_nonneg (Real.cosh_pos K).le hu)
  linarith only [hh]

theorem monotone (a b : I → V) (K : ℝ) (hk : 0≤K) (p : V → ℕ) : Monotone (fun E => corr E a b K p) := by
  intro E F h
  have grow (S : Finset I) : corr E a b K p ≤ corr (E∪S) a b K p := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e S _ ih =>
      rw [Finset.union_insert]
      by_cases hm : e∈E∪S
      · simpa [Finset.insert_eq_of_mem hm] using ih
      · exact ih.trans (insert_le _ _ _ _ hk _ _ hm)
  simpa [Finset.union_eq_right.mpr h] using grow F

theorem source_embed (E : Finset I) (a b : I → V) (c f : I → W) (j : V ↪ W)
    (ha : ∀ e∈E,j (a e)=c e) (hb : ∀ e∈E,j (b e)=f e) (p : V → ℕ) (q : W → ℕ)
    (hp : ∀ v,q (j v)=p v) (out : ∀ w,w∉Set.range j → q w=0) (u : ℝ) :
    source E a b u p=source E c f u q := by
  apply Finset.sum_congr rfl
  intro H hH
  have sub := Finset.mem_powerset.mp hH
  have di (v : V) : deg c f H (j v)=deg a b H v := by
    apply Finset.sum_congr rfl
    intro e he
    simp [ends,←ha e (sub he),←hb e (sub he)]
  have doff (w : W) (hw : w∉Set.range j) : deg c f H w=0 := by
    apply Finset.sum_eq_zero
    intro e he
    have ne (z : V) : w≠j z := fun h => hw ⟨z,h.symm⟩
    simp [ends,←ha e (sub he),←hb e (sub he),ne]
  have iff : (∀ v,Even (p v+deg a b H v)) ↔ ∀ w,Even (q w+deg c f H w) := by
    constructor
    · intro h w
      by_cases hw : w∈Set.range j
      · obtain ⟨v,rfl⟩ := hw; simpa only [hp,di] using h v
      · simp [out w hw,doff w hw]
    · intro h v; simpa only [hp,di] using h (j v)
  simp only [iff]

theorem corr_embed (E : Finset I) (a b : I → V) (c f : I → W) (j : V ↪ W)
    (ha : ∀ e∈E,j (a e)=c e) (hb : ∀ e∈E,j (b e)=f e) (K : ℝ) (x y : V) :
    corr E a b K (ends x y)=corr E c f K (ends (j x) (j y)) := by
  simp only [corr,exact_correlation]
  congr 1
  · apply source_embed E a b c f j ha hb
    · intro v; simp [ends]
    · intro w hw
      have ne (z : V) : w≠j z := fun h => hw ⟨z,h.symm⟩
      simp [ends,ne]
  · exact source_embed E a b c f j ha hb _ _ (fun _ => rfl) (fun _ _ => rfl) _

end
end GibbsMono105

