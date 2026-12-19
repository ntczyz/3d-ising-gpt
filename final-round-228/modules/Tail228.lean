import Gap228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

def partialSum (m:ℕ→ℝ) (w:ℝ) (N:ℕ) := ∑ k∈range N,term m w k

theorem tailFinite (m : ℕ→ℝ) (w : ℝ) (b : bounded m) (a : w∈Set.Icc 0 1)
    (N M : ℕ) (l : 0<N) (h : N≤M) :
    0≤partialSum m w M-partialSum m w N ∧
    partialSum m w M-partialSum m w N ≤ w^(N+1)/√(N:ℝ)-w^(N+1)/√(M:ℝ) := by
  induction M,h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have g := stepTerm m w b a N k l hk
    have u : partialSum m w (k+1)=partialSum m w k+term m w k :=
      sum_range_succ _ _
    rw [u,Nat.cast_succ]
    exact ⟨by linarith only [ih.1,termPos m w b a.1 k],by linarith only [ih.2,g]⟩

theorem momentSeries (m : ℕ→ℝ) (w : ℝ) (b : bounded m) (a : w∈Set.Icc 0 1) :
    Summable (term m w) := by
  apply summable_of_sum_le (c:=partialSum m w 1 + w^(1+1)/√(1:ℝ)) (termPos m w b a.1)
  intro s
  let M := s.sup id+1
  have h : s⊆range M := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  have q := (tailFinite m w b a 1 M (by decide) (Nat.succ_pos _)).2
  rw [Nat.cast_one] at q
  have v := div_nonneg (pow_nonneg a.1 (1+1)) (sqrt_nonneg (M:ℝ))
  apply (sum_le_sum_of_subset_of_nonneg h (fun i _ _=>termPos m w b a.1 i)).trans
  change partialSum m w M ≤ _
  linarith only [q,v]

theorem tailEstimate (m : ℕ→ℝ) (w : ℝ) (b : bounded m) (a : w∈Set.Icc 0 1)
    (N : ℕ) (l : 0<N) :
    0≤(∑' k,term m w k)-partialSum m w N ∧
    (∑' k,term m w k)-partialSum m w N ≤ w^(N+1)/√(N:ℝ) := by
  have h := (momentSeries m w b a).hasSum.tendsto_sum_nat.sub_const (partialSum m w N)
  constructor
  · apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop N] with M hm
    exact (tailFinite m w b a N M l hm).1
  · apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop N] with M hm
    exact (tailFinite m w b a N M l hm).2.trans
      (sub_le_self _ (div_nonneg (pow_nonneg a.1 _) (sqrt_nonneg _)))

#print axioms tailFinite
#print axioms momentSeries
#print axioms tailEstimate

end Audit228
end
