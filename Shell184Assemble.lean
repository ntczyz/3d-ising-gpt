import Shell184Estimate
import Shell184Geometry
namespace Shell184
open Finset Real

/-- Coefficients from m-2 inner cuts, one top cut and the negative chord. -/
theorem combine {ι : Type} (s : Finset ι) (m N P T J : ℝ)
    (S b : ι → ℝ) (t : ℝ) (count : (s.card:ℝ) = m-2)
    (bulk : ∀ j ∈ s, S j = 2*P-5*(2*N)+b j)
    (top : 2*T = 2*P-4*(2*N)+2*t) :
    (∑ j ∈ s, S j)+T-J =
      (8*m-11)*N + (2*m-3)*(P-9*N) + ((∑ j ∈ s, b j)+t-J) := by
  have a : ∑ j ∈ s, S j = ∑ j ∈ s, (2*P-5*(2*N)+b j) := sum_congr rfl bulk
  rw [a,sum_add_distrib,sum_const,nsmul_eq_mul,count]
  linarith only [top]

/-- Quantitative relative error. The constant does not grow with m. -/
theorem eight (m N P A E C D : ℝ) (hm : 2 ≤ m) (hn : 0 < N)
    (eq : A = (8*m-11)*N + (2*m-3)*(P-9*N) + E)
    (step : m*|P-9*N| ≤ C*N) (rem : |E| ≤ D*N) :
    |A/N-8*m| ≤ 11+2*C+D := by
  have den : A/N*N=A := by field_simp [hn.ne']
  rw [← den] at eq
  have u := mul_le_mul_of_nonneg_left (le_abs_self (P-9*N)) (show 0 ≤ 2*m-3 by linarith)
  have v := mul_le_mul_of_nonneg_left (neg_le_abs (P-9*N)) (show 0 ≤ 2*m-3 by linarith)
  have i := abs_nonneg (P-9*N)
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_right _ hn
    linarith only [eq,v,i,step,rem,neg_le_abs E]
  · apply le_of_mul_le_mul_right _ hn
    linarith only [eq,u,i,step,rem,le_abs_self E,hn]

theorem bounded_factor (m N A B : ℝ) (hn : 0 < N) (hm : 0 < m)
    (h : |A/N-8*m| ≤ B) (large : B ≤ m) :
    N ≤ A/m ∧ A/m ≤ 9*N := by
  have a := abs_le.mp h
  rw [le_div_iff hm,div_le_iff hm]
  have l := (le_div_iff hn).mp (show m ≤ A/N by linarith)
  have u := (div_le_iff hn).mp (show A/N ≤ 9*m by linarith)
  constructor <;> linarith only [l,u]

/-- For a summable nonnegative series that dominates the leading one,
a finite polynomial adjustment is harmless. Use the same endpoint obstruction. -/
theorem inherit_gap (g a : ℕ → ℝ) {L : ℝ} (hL : 1 ≤ L)
    {v : ℕ → ℝ → ℝ} (h : Shell183.Jet L v)
    (ge : ∀ j, g j ≤ a j)
    (gap : ∀ x, L ≤ x → ∃ V : ℝ, 1/6 ≤ x*V ∧
      HasSum (fun j => g j*(1-(1-exp (-x))^(j+2))) V ∧
      HasSum (fun j => a j*(1-(1-exp (-x))^(j+2))) (v 0 x))
    (k : ℕ) (s : Finset ℕ) (b : ℕ → ℝ) (M : ℝ) :
    ¬ ∀ x, L ≤ x → |v k x + ∑ i ∈ s, b i*v (i+(k+1)) x| ≤ M*exp (-x) := by
  apply Shell183.noODE h (show (0:ℝ) < 1/6 by norm_num) _ k s b M
  intro x hx
  obtain ⟨V,t,p,q⟩ := gap x hx
  have l := hL.trans hx
  have r : 0 ≤ 1-exp (-x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [l]))
  apply t.trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  refine hasSum_le ?_ p q
  intro j
  exact mul_le_mul_of_nonneg_right (ge j)
    (sub_nonneg.mpr (pow_le_one _ r (by linarith [exp_pos (-x)])))

#print axioms combine
#print axioms eight
#print axioms bounded_factor
#print axioms inherit_gap
end Shell184
