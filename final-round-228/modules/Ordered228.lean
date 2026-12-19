import Exact228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

def physicalMom (K : ℝ) := table (exp (-2*K))

theorem momentZero (K:ℝ) : physicalMom K 0=1 := by
  simp [physicalMom,table,foldCoeff]

theorem momentMono (K:ℝ) (hK:0≤K) : Antitone (physicalMom K) := by
  intro i j h
  obtain ⟨a,b⟩ := tempRange K hK
  obtain ⟨r,e,u,z,_⟩ := torSplit (2*j+3) _ a b (by omega)
  unfold physicalMom
  rw [←stableTable _ _ a b r e u i (by omega),←stableTable _ _ a b r e u j (by omega)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  exact fun k _=>pow_le_pow_of_le_one (z k).1 (z k).2.le h

theorem momentIcc (K:ℝ) (hK:0≤K) (n:ℕ) : physicalMom K n∈Set.Icc 0 1 := by
  refine ⟨?_,(momentMono _ hK (Nat.zero_le _)).trans_eq (momentZero K)⟩
  rcases Nat.eq_zero_or_pos n with h|h
  · rw [h,momentZero];exact zero_le_one
  obtain ⟨a,b⟩ := tempRange K hK
  exact (boundedTable _ a b n h).1

def magneticSeries (m:ℕ→ℝ) (w:ℝ) := ∑' k,m k*w^k

theorem magSummable (m:ℕ→ℝ) (hm:∀ k,m k∈Set.Icc 0 1) (w:ℝ) (hw:w∈Set.Ico 0 1) :
    Summable (fun k=>m k*w^k) :=
  Summable.of_nonneg_of_le (fun k=>mul_nonneg (hm k).1 (pow_nonneg hw.1 k))
    (fun k=>mul_le_of_le_one_left (pow_nonneg hw.1 _) (hm k).2)
    (summable_geometric_of_lt_one hw.1 hw.2)

#print axioms momentMono
#print axioms momentZero
#print axioms momentIcc
#print axioms magSummable

end Audit228
end
