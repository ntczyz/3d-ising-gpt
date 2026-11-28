import ThermalSeries105
import Mathlib.Analysis.SpecialFunctions.Exponential
namespace ClosedThermal105
open Filter AllSources105 ThermalSeries105
open scoped Topology
noncomputable section
def limitK : ℝ := Real.log (11/9)/2
theorem limit_pos : 0<limitK := div_pos (Real.log_pos (by norm_num)) (by norm_num)
theorem temp (K : ℝ) (hK : K∈Set.Ioo (0:ℝ) limitK) : 0<K.tanh ∧ K.tanh<1/10 := by
  have h : Real.exp (-K)<Real.exp K := Real.exp_lt_exp.mpr (by linarith [hK.1])
  have ee : Real.exp K*Real.exp K < 11/9 := by
    rw [←Real.exp_add,←Real.exp_log (by norm_num : (0:ℝ)<11/9),Real.exp_lt_exp]
    have q := hK.2; dsimp [limitK] at q; linarith
  have pp : Real.exp K*Real.exp (-K)=1 := by rw [←Real.exp_add]; simp
  constructor
  · rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq]
    exact div_pos (div_pos (sub_pos.mpr h) (by norm_num)) (Real.cosh_pos _)
  · rw [Real.tanh_eq_sinh_div_cosh,div_lt_iff (Real.cosh_pos _),Real.sinh_eq,Real.cosh_eq]
    have cmp : Real.exp K * (Real.exp K*9-Real.exp (-K)*11)<0 := by nlinarith only [ee,pp]
    have cmp' := (mul_neg_iff.mp cmp).resolve_right (fun h => (Real.exp_pos K).not_lt h.1)
    linarith [cmp'.2]

theorem thermal (K : ℝ) : AnalyticAt ℝ Real.tanh K := by
  have ex (t : ℝ) : AnalyticAt ℝ Real.exp t := by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.exp_analytic _
  have negx : AnalyticAt ℝ (fun t : ℝ => Real.exp (-t)) K := (ex (-K)).comp (f:=fun t : ℝ => -t) (analyticAt_id ℝ K).neg
  have sin : AnalyticAt ℝ Real.sinh K := by
    change AnalyticAt ℝ (fun x : ℝ => x.sinh) K
    simpa only [Pi.sub_apply,Real.sinh_eq,div_eq_mul_inv] using ((ex K).sub negx).mul (analyticAt_const (v:=(2:ℝ)⁻¹))
  have cos : AnalyticAt ℝ Real.cosh K := by
    change AnalyticAt ℝ (fun x : ℝ => x.cosh) K
    simpa only [Pi.add_apply,Real.cosh_eq,div_eq_mul_inv] using ((ex K).add negx).mul (analyticAt_const (v:=(2:ℝ)⁻¹))
  change AnalyticAt ℝ (fun x : ℝ => x.tanh) K
  simpa only [Real.tanh_eq_sinh_div_cosh,div_eq_mul_inv] using sin.mul (cos.inv (Real.cosh_pos _).ne')

theorem all (s : A) : AnalyticOn ℝ (fun K => C K s) (Set.Ioo (0:ℝ) limitK) := by
  let r : ℝ := 1/10
  have hr : 0<r := by norm_num [r]
  have mild : (1+r)^6≤2 := by norm_num [r]
  let P := (rules.unfoldSystem r (budget r hr.le mild)).series (s,0)
  have ins {x : ℝ} (hx : x∈Set.Ioo (0:ℝ) limitK) : |x.tanh/r|<1 := by
    obtain ⟨a,b⟩ := temp x hx
    rw [abs_of_pos (div_pos a hr),div_lt_iff hr,one_mul]; exact b
  intro K hK
  have atP : AnalyticAt ℝ P.sum (K.tanh/r) := (rules.unfoldSystem _ _).analytic _ _ (ins hK)
  have par : AnalyticAt ℝ (fun t : ℝ => t.tanh/r) K := by
    simpa only [div_eq_mul_inv] using (thermal K).mul (analyticAt_const (v:=r⁻¹))
  apply (atP.comp (f:=fun t : ℝ => t.tanh/r) par).congr
  filter_upwards [isOpen_Ioo.mem_nhds hK] with t ht using (series r hr mild s t ht.1.le (ins ht)).symm

theorem physical (n : ℕ) : AnalyticOn ℝ (fun K => FreeState105.correlation K n) (Set.Ioo (0:ℝ) limitK) := by
  simpa only [axial] using all (axis n)
theorem generic : ∃ E : Set ℝ,E.Countable ∧ ∀ K∈Set.Ioo (0:ℝ) limitK,K∉E → ∀ m warm : ℕ,
      ∀ (F : Type*) [Field F] [Algebra ℝ F],
      ¬ ∃ (T : Matrix (Fin m) (Fin m) F) (a b : Fin m → F),
        ∀ n,algebraMap ℝ F (FreeState105.correlation K (warm+n))⁻¹=FieldRank105.prop m T a b n :=
  GenericTemp105.generic limitK limit_pos (ThermalInput105.analytic_ratio limitK physical)
end
end ClosedThermal105
#print axioms ClosedThermal105.generic
