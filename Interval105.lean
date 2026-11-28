import PhysicalScale105

namespace Interval105
open Filter PhysicalScale105
open scoped Topology
noncomputable section

theorem floor_bounds (u : ℝ) (hu : 0<u) :
    1-u≤(⌊u⁻¹⌋₊:ℝ)*u ∧ (⌊u⁻¹⌋₊:ℝ)*u≤1 := by
  have a := Nat.floor_le (inv_nonneg.mpr hu.le)
  have b := Nat.lt_floor_add_one u⁻¹
  have aa := mul_le_mul_of_nonneg_right a hu.le
  have bb := mul_lt_mul_of_pos_right b hu
  rw [inv_mul_cancel hu.ne'] at aa bb
  constructor <;> linarith

theorem floor_data : let L := 𝓝[>] (0:ℝ)
    let n := fun K : ℝ => ⌊(Real.tanh K)⁻¹⌋₊
    Tendsto n L atTop ∧ Tendsto Real.tanh L (𝓝 0) ∧
    Tendsto (fun K => (n K:ℝ)*Real.tanh K) L (𝓝 1) ∧ (∀ᶠ K in L,0<Real.tanh K) := by
  let L := 𝓝[>] (0:ℝ)
  let n := fun K : ℝ => ⌊(Real.tanh K)⁻¹⌋₊
  have hu : Tendsto Real.tanh L (𝓝 0) := by
    have ce : Continuous Real.exp := Real.continuous_exp
    have cn : Continuous (fun x : ℝ => Real.exp (-x)) := ce.comp continuous_neg
    have ca := (ce.sub cn).div_const 2
    have cb := (ce.add cn).div_const 2
    have cv := (ca.continuousAt (x:=0)).div (cb.continuousAt (x:=0)) (by norm_num)
    change Tendsto (fun x : ℝ => Real.tanh x) L _
    simp only [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq]
    simpa using cv.tendsto.mono_left (show L≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  have pos : ∀ᶠ K in L,0<Real.tanh K := by
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)] with K h
    rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq]
    change 0<K at h
    exact div_pos (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)) (Real.cosh_pos _)
  have hu' : Tendsto Real.tanh L (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hu,pos⟩
  have hn : Tendsto n L atTop := tendsto_nat_floor_atTop.comp (tendsto_inv_zero_atTop.comp hu')
  have hs : Tendsto (fun K => (n K:ℝ)*Real.tanh K) L (𝓝 1) := by
    have lo : Tendsto (fun k => 1-Real.tanh k) L (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    · exact pos.mono (fun _ p => (floor_bounds _ p).1)
    · exact pos.mono (fun _ p => (floor_bounds _ p).2)
  exact ⟨hn,hu,hs,pos⟩

theorem interval (m : ℕ) (C : ℝ → ℕ → ℝ)
    (physical : ∀ᶠ K in 𝓝[>] (0:ℝ),∀ d,BoxLimit d K (C K d)) :
    ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε →
      ¬ ∃ (T : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ),
      ∀ d,C K d=TransferLimit104.propagate m T a b d := by
  let L := 𝓝[>] (0:ℝ)
  let n := fun K : ℝ => ⌊(Real.tanh K)⁻¹⌋₊
  obtain ⟨hn,hu,hs,pos⟩ := floor_data
  obtain ⟨ε,hε,all⟩ := mem_nhdsWithin_Ioi_iff_exists_Ioo_subset.mp (hidden L m n id C hn hu hs pos physical)
  exact ⟨ε,hε,fun K h hK => all ⟨h,hK⟩⟩

end
end Interval105




