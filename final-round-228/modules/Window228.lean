import Right228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

def window (K:ℝ) (N:ℕ) := ∑j∈range (N+1),physicalMom K j

theorem geomUpper (x:ℝ) (hx:x∈Set.Ico 0 1) (M:ℕ) :
    ∑j∈range M,x^j≤1/(1-x) := by
  rw [le_div_iff (sub_pos.mpr hx.2),geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx.1 _)

theorem momIntegrate {I:Type} [Fintype I] (z:I→ℝ) (M:ℕ) (w:ℝ) :
    ∑ k∈range M,mom z k*w^k = (∑i,∑ k∈range M,(w*z i)^k)/(Fintype.card I:ℝ) := by
  simp only [mom,div_mul_eq_mul_div,←sum_div,sum_mul,mul_pow]
  rw [sum_comm]
  simp only [mul_comm]

theorem magCutoff (K u:ℝ) (hk:0≤K) (hu:u∈Set.Ioo 0 1)
    (N M:ℕ) (e:u^2*((N:ℝ)+1)=1) :
    ∑j∈range M,physicalMom K j*(1-u^2)^j ≤ window K N := by
  obtain ⟨a,b⟩ := tempRange _ hk
  obtain ⟨r,p,c,z,_⟩ := torSplit (2*(N+M)+3) _ a b (by omega)
  let v := fun i=>axis (r i)
  have s (k:ℕ) (h:k≤N+M) : physicalMom K k=mom v k :=
    (stableTable _ _ a b r p c k (by omega)).symm
  have t : window K N=∑j∈range (N+1),mom v j*(1:ℝ)^j := by
    apply sum_congr rfl
    intro i hi
    have d := mem_range.mp hi
    rw [one_pow,mul_one,s i (by omega)]
  have l : (∑j∈range M,physicalMom K j*(1-u^2)^j)=∑j∈range M,mom v j*(1-u^2)^j := by
    apply sum_congr rfl
    intro i hi
    have d := mem_range.mp hi
    rw [s i (by omega)]
  rw [l,t,momIntegrate,momIntegrate]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  have w := wave u ⟨hu.1.le,hu.2.le⟩
  have h : (1-u^2)*v i∈Set.Ico 0 1 :=
    ⟨mul_nonneg w.1 (z i).1,(mul_le_of_le_one_left (z i).1 w.2).trans_lt (z i).2⟩
  rw [one_mul]
  exact (geomUpper _ h M).trans
    (compareWindow N (v i) u e (sub_pos.mpr h.2) ⟨(z i).1,(z i).2.le⟩)

/-- Equation (8.4) at every positive N and every ferromagnetic K. -/
theorem magnetBound (K:ℝ) (N:ℕ) (hk:0≤K) (hn:0<N) :
    zeroFieldRight K≤1/√((N:ℝ)+1)*window K N := by
  let u := 1/√((N:ℝ)+1)
  obtain ⟨a,b,e⟩ := tune N hn
  have g : u∈Set.Ioo 0 1 := ⟨a,b⟩
  have w : 1-u^2∈Set.Ico 0 1 :=
    ⟨(wave u ⟨a.le,b.le⟩).1,sub_lt_self _ (pow_pos g.1 2)⟩
  apply (signalBound _ u hk g).trans
  apply mul_le_mul_of_nonneg_left _ g.1.le
  apply le_of_tendsto (magSummable _ (momentIcc _ hk) _ w).hasSum.tendsto_sum_nat
  filter_upwards with M
  exact magCutoff _ _ hk g N M e

#print axioms momIntegrate
#print axioms magCutoff
#print axioms magnetBound

end Audit228
end
