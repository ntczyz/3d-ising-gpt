import Log228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

theorem stableBound (m : ℕ→ℝ) (M : ℕ→ℕ→ℝ) (b : ∀L,bounded (M L))
    (s : ∀n,∀ᶠ L in atTop,M L n=m n) : bounded m := by
  intro n hn
  obtain ⟨L,v⟩ := (s n).exists
  rw [←v]
  exact b L n hn

theorem squeezeMoments (m : ℕ→ℝ) (M : ℕ→ℕ→ℝ) (b : ∀L,bounded (M L))
    (s : ∀n,∀ᶠ L in atTop,M L n=m n) (w:ℝ) (h:w∈Set.Icc 0 1) :
    Tendsto (fun L=>∑' k,term (M L) w k) atTop (𝓝 (∑' k,term m w k)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have r : Tendsto (fun n:ℕ=>1/√(n:ℝ)) atTop (𝓝 0) := by
    simpa only [sqrt_div (zero_le_one : (0:ℝ)≤1),sqrt_one,sqrt_zero]
      using tendsto_one_div_atTop_nhds_zero_nat.sqrt
  obtain ⟨N,hn,v⟩ := ((eventually_gt_atTop (0:ℕ)).and (r.eventually (gt_mem_nhds hε))).exists
  have p : w^(N+1)/√(N:ℝ)<ε :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (pow_le_one _ h.1 h.2) (sqrt_nonneg _)) v
  have a : ∀ᶠ L in atTop,∀k∈range N,M L (k+1)=m (k+1) :=
    (eventually_all_finset _).mpr (fun k _=>s (k+1))
  filter_upwards [a] with L g
  have d : partialSum (M L) w N=partialSum m w N := by
    apply sum_congr rfl
    intro k hk
    rw [term,term,g k hk]
  obtain ⟨x,y⟩ := tailEstimate m w (stableBound m M b s) h N hn
  obtain ⟨x',y'⟩ := tailEstimate (M L) w (b L) h N hn
  rw [d] at x' y'
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [p,x',y],by linarith only [p,x,y']⟩

theorem gasLimit {A B : ℕ→Type} [∀L,Fintype (A L)] [∀L,Nonempty (A L)] [∀L,Fintype (B L)]
    (k e : ∀L,B L→ℕ) (y : ℝ) (z : ∀L,A L→ℝ) (m : ℕ→ℝ) (u : ℝ)
    (hy : 0≤y) (hu : u∈Set.Icc 0 1) (unit : ∀L,∃i,k L i=0 ∧ e L i=0)
    (ez : ∀L i,z L i∈Set.Ico 0 1) (f : ∀L,fold (z L) (gas (k L) (e L) y))
    (s : ∀n,∀ᶠ L in atTop,mom (z L) n=m n) :
    Tendsto (fun L=>log (gas (k L) (e L) y (fug u))/Fintype.card (A L))
      atTop (𝓝 (log 2-log (1+u)-∑' k,term m (1-u^2) k)) := by
  have g (L : ℕ) := gasPos (k L) (e L) y hy (unit L)
  have b (L : ℕ) : bounded (mom (z L)) :=
    fun n hn=>momentBound _ _ (ez L) (antiFold _ _ (ez L) (f L) (g L)
      (gasMono (k L) (e L) y hy)) hn
  have t := squeezeMoments m _ b s _ (wave _ hu)
  have j (L : ℕ) := gasIdentity _ (ez L) _ (f L) (g L) u hu
  simp_rw [j]
  exact tendsto_const_nhds.sub t

#print axioms stableBound
#print axioms squeezeMoments
#print axioms gasLimit

end Audit228
end
