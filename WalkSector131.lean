import DirectedSector131
import WalkProduct131

namespace WalkSector131
open scoped BigOperators
open DirectedSector131 RodBranch131 WalkProduct131 PowerSeries
noncomputable section

theorem term (n k : ℕ) : coeff ℝ k (gain (f n))=rodTerm k (n+1) := by
  rw [factor_gain,two_mul,map_add,map_sub,map_add]
  change _ = _-2*_+_
  unfold energy RodInteraction131.localE
  ring

theorem scaled (m k : ℕ) (s : S) :
    coeff ℝ k ((m:S)*s)=(m:ℝ)*coeff ℝ k s := by
  rw [←map_natCast (C ℝ) m,coeff_C_mul]

theorem truncation (n k : ℕ) : coeff ℝ k (gain (product n))=
    ∑ j∈Finset.range (n+1),(3:ℝ)^j*rodTerm k j := by
  rw [product_gain,map_add,map_sum,Finset.sum_range_succ' _ n]
  simp only [pow_zero,one_mul]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [scaled,term,Nat.cast_pow,Nat.cast_ofNat]
  · exact congrArg (coeff ℝ k) (energy_id 1).symm

theorem below (n k : ℕ) (small : k<4*n+6) : rodTerm k n=0 := by
  let w := List.replicate n (0:Fin 3)
  have len : w.length=n := List.length_replicate _ _
  have pr := (DirectedFamily131.valid w).2
  have zero := CubicSupport131.cost_cutoff (DirectedFamily131.path w) (DirectedFamily131.path w) k
    (show k<CubicSupport131.per (DirectedFamily131.path w) by rw [pr,len]; exact small)
  rw [←transfer_term,←len,←DirectedRod131.weight w k]
  exact zero

theorem full (k : ℕ) : coeff ℝ k (gain (product k))=contribution k := by
  rw [truncation,sector_by_transfer]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro n hn outside
  have skip : ¬4*n+6≤k := fun h => outside (Finset.mem_filter.mpr ⟨hn,h⟩)
  rw [below n k (by omega),mul_zero]

theorem resums (N k : ℕ) (mature : k<4*N+10) :
    coeff ℝ k (gain (product N))=∑ s∈sector k,Orbit131.weight k s := by
  rw [sum_sector,←full]
  exact (WalkProduct131.stable N (max N k) k (le_max_left _ _) mature).symm.trans
    (WalkProduct131.stable k (max N k) k (le_max_right _ _) (by omega))

theorem physical_split (N k : ℕ) (mature : k<4*N+10) :
    3*(CubicBranch130.coeff k:ℝ)=coeff ℝ k (gain (product N))+
      ∑ s∈Catalogue131.catalog k \ sector k,Orbit131.weight k s := by
  rw [resums N k mature,sum_sector]
  exact decompose k
end
end WalkSector131
