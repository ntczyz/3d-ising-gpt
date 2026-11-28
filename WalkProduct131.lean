import RodBranch131

namespace WalkProduct131
open PowerSeries RodBranch131 RodTransfer131
open scoped BigOperators
noncomputable section

def f (j : ℕ) : S := 1+X^(4*j+10)*(1-X^2)^(j+1)*(q (j+1)^2)⁻¹
def energy (j : ℕ) := Linked131.F CubicSupport131.per (rod j)

theorem factor (j : ℕ) : f j*q (j+1)^2=q (j+2)*q j := by
  have hu : constantCoeff ℝ (q (j+1)^2)=1 := by simp [q_unit]
  rw [f,add_mul,one_mul,mul_assoc _ _ (q (j+1)^2),inv_unit hu,mul_one,←cassini,cas]
  ring

theorem unit (j : ℕ) : constantCoeff ℝ (f j)=1 := by
  have h := congrArg (constantCoeff ℝ) (factor j)
  simpa only [map_mul,map_pow,q_unit,one_pow,mul_one] using h

theorem one_gain : gain (1:S)=0 := by simp [gain,Pressure131.E_one]

theorem gain_pow {v : S} (hv : constantCoeff ℝ v=1) (n : ℕ) :
    gain (v^n)=(n:S)*gain v := by
  induction n with
  | zero => simp [one_gain]
  | succ n ih =>
    rw [pow_succ,gain_mul (by simp [hv]) hv,ih,Nat.cast_succ]
    ring

theorem energy_id (n : ℕ) : energy n=gain (q n) := rod_energy n

theorem factor_gain (j : ℕ) : gain (f j)=energy (j+2)-2*energy (j+1)+energy j := by
  have h := congrArg gain (factor j)
  rw [gain_mul (unit j) (by simp [q_unit]),gain_mul (q_unit _) (q_unit _),gain_pow (q_unit _)] at h
  simp only [energy_id]
  linear_combination h

def product (N : ℕ) : S := q 1*∏ j∈Finset.range N,(f j)^(3^(j+1))

theorem product_unit (N : ℕ) : constantCoeff ℝ (product N)=1 := by
  simp [product,q_unit,unit]

theorem product_gain (N : ℕ) : gain (product N)=gain (q 1)+
    ∑ j∈Finset.range N, ((3^(j+1):ℕ):S)*gain (f j) := by
  induction N with
  | zero => simp [product]
  | succ n ih =>
    have step : product (n+1)=product n*(f n)^(3^(n+1)) := by
      rw [product,product,Finset.prod_range_succ,mul_assoc]
    rw [step,gain_mul (product_unit n) (by simp [unit]),ih,gain_pow (unit n),Finset.sum_range_succ]
    ring

theorem physical_product (N : ℕ) : gain (product N)=energy 1+
    ∑ j∈Finset.range N, ((3^(j+1):ℕ):S)*(energy (j+2)-2*energy (j+1)+energy j) := by
  rw [product_gain,energy_id]
  simp only [factor_gain]

theorem gain_order (j : ℕ) : (X:S)^(4*j+10)∣gain (f j) := by
  have close : (X:S)^(4*j+10)∣f j-1 := by
    refine ⟨(1-X^2)^(j+1)*(q (j+1)^2)⁻¹,?_⟩
    unfold f
    ring
  simpa only [one_gain,sub_zero] using
    gain_congr (unit j) (show constantCoeff ℝ (1:S)=1 from map_one _) _ close

theorem stable (n m k : ℕ) (hn : n≤m) (hk : k<4*n+10) :
    coeff ℝ k (gain (product m))=coeff ℝ k (gain (product n)) := by
  induction m,hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have mul := dvd_mul_of_dvd_right (gain_order m) ((3^(m+1):ℕ):S)
    have low := X_pow_dvd_iff.mp mul k (by omega)
    rw [product_gain,Finset.sum_range_succ,←add_assoc,←product_gain,map_add,low,add_zero,ih]

end
end WalkProduct131
