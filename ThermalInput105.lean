import GenericTemp105
namespace ThermalInput105
open FreeState105 PhysicalScale105 Filter CoreBox105
noncomputable section
theorem core_pos (N : ℕ) (u : ℝ) (hu : 0≤u) : 0<CoreLimit105.core N u := by
  let f (k : ℕ) := CoreLimit105.coeff N k u*(Return100.returning k).card
  have sum : Summable f := by
    apply summable_of_ne_finset_zero (s:=Finset.range (N+1))
    intro k hk
    have h : N<k := by simpa [Nat.lt_succ_iff] using hk
    simp [f,CoreLimit105.coeff,Nat.choose_eq_zero_of_lt h]
  have low := le_tsum sum 0 (fun n _ => by dsimp [f,CoreLimit105.coeff]; positivity)
  have z : (Return100.returning 0).card=1 := by decide
  have e : f 0=1 := by simp [f,CoreLimit105.coeff,z]
  exact lt_of_lt_of_le (by rw [e]; norm_num) low
theorem positive (K : ℝ) (hk : 0<K) (d : ℕ) : 0<correlation K d := by
  have h : Real.exp (-K)<Real.exp K := Real.exp_lt_exp.mpr (by linarith)
  have hu : 0<Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq]
    exact div_pos (div_pos (sub_pos.mpr h) (by norm_num)) (Real.cosh_pos _)
  have h1 : Real.tanh K≤1 := by
    rw [Real.tanh_eq_sinh_div_cosh,div_le_iff (Real.cosh_pos _),Real.sinh_eq,Real.cosh_eq]
    linarith [Real.exp_pos (-K)]
  let u := Real.tanh K
  have lo := in_box d (footprint d) (by rfl) K hu.le h1
  have finite : 0<box (footprint d) d K := by
    rw [box,dif_pos (by rfl)]
    apply lt_of_lt_of_le _ lo
    exact div_pos (mul_pos (pow_pos hu _) (core_pos _ _ hu.le)) (by positivity)
  apply finite.trans_le
  exact le_ciSup (show BddAbove (Set.range (fun D => box D d K)) from ⟨1,fun _ ⟨D,e⟩ => e ▸ (FreeState105.box_bounds D d K hk.le).2⟩) (footprint d)
theorem analytic_ratio (r : ℝ) (h : ∀ n,AnalyticOn ℝ (fun K => correlation K n) (Set.Ioo 0 r)) :
    ∀ n,AnalyticOn ℝ (fun K => GenericTemp105.R K n) (Set.Ioo 0 r) := by
  intro n K hK
  exact (h n K hK).inv (positive _ hK.1 _).ne'
end
end ThermalInput105
#print axioms ThermalInput105.positive
