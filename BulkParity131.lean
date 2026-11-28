import BulkLimit131

namespace BulkParity131
open scoped BigOperators
open JetDisk130 RectGas130 Pressure131 InteriorBulk131 Filter
noncomputable section

theorem fixed_partition {n : ℕ} (hn : n%2=1) (l : ℕ) :
    c (Q l l l (inside l l l)) n=0 := by
  change PowerSeries.coeff ℝ n ((grid l l l).Z weights (inside l l l))=0
  rw [←physical_shell _ _ _ false,map_sum]
  apply Finset.sum_eq_zero
  intro s _
  simp only [weights,Finset.prod_const,PowerSeries.coeff_X_pow]
  apply if_neg
  intro h
  have p := Nat.even_iff.mp (EvenWall130.occupied_even s.val s.property)
  omega

theorem fixed_energy (l k : ℕ) (odd : k%2=1) :
    BulkLimit131.total l k (inside l l l)=0 := by
  let q:=Q l l l (inside l l l)
  let h:=energy l l l (inside l l l)
  change c h k=0
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have co := congrArg (PowerSeries.coeff ℝ k) (energy_identity l l l (inside l l l))
    rw [two_mul,map_add,PowerSeries.coeff_mul] at co
    change (∑ p∈Finset.antidiagonal k,c h p.1*c q p.2)=c (E q) k+c (E q) k at co
    rw [coeff_E,fixed_partition odd l,mul_zero,add_zero,Finset.sum_eq_single (k,0)] at co
    · have one : c q 0=1 := by
        rw [c,PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact constant_one _ _
      simpa only [one,mul_one] using co
    · intro p hp ne
      have eq := Finset.mem_antidiagonal.mp hp
      have low : p.1<k := by
        by_contra! bad
        apply ne
        exact Prod.ext (by omega) (by omega)
      by_cases hp1 : p.1%2=1
      · rw [ih _ low hp1,zero_mul]
      · rw [show c q p.2=0 from fixed_partition (by omega) l,mul_zero]
    · intro contra
      exact (contra (Finset.mem_antidiagonal.mpr (Nat.add_zero _))).elim

theorem odd_coeff (k : ℕ) (odd : k%2=1) : CubicBranch130.coeff k=0 := by
  have h:=BulkLimit131.fixed_limit k
  simp_rw [fixed_energy _ k odd,zero_div] at h
  have eq0 : (0:ℝ)=3*av k := tendsto_nhds_unique tendsto_const_nhds h
  have real0 : (CubicBranch130.coeff k:ℝ)=0 := by change 0=3*(CubicBranch130.coeff k:ℝ) at eq0; linarith
  exact_mod_cast real0

theorem even_complex (w : ℂ) :
    (∑' k : ℕ,(CubicBranch130.coeff k:ℂ)*(-w)^k)=∑' k : ℕ,(CubicBranch130.coeff k:ℂ)*w^k := by
  apply tsum_congr
  intro k
  by_cases even : Even k
  · rw [even.neg_pow]
  · have odd : k%2=1 := by rw [Nat.even_iff] at even; omega
    rw [odd_coeff k odd]; simp

theorem even_cutoff (w : ℂ) (hw : ‖w‖≤radius) (j : ℕ) :
    ‖(∑' k : ℕ,(CubicBranch130.coeff k:ℂ)*w^k) -
      ∑ k∈Finset.range (2*j+1),(CubicBranch130.coeff k:ℂ)*w^k‖≤
        (‖w‖/radius)^(2*j+2)*(2/25) := by
  have h := CubicBranch130.cutoff w hw (2*j+1+1)
  rw [Finset.sum_range_succ,odd_coeff (2*j+1) (by omega)] at h
  simpa using h

end
end BulkParity131
