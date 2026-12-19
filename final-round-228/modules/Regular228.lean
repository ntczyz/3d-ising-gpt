import ExistsRoot228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

/-- A consequence of joint analyticity below the critical coupling.
    This external input is stated in physical variables, without any root data. -/
def regularBelow (Kc:ℝ) : Prop := ∀a:ℝ,0≤a→a<Kc→∃B δ:ℝ,0<δ ∧
  ∀K∈Set.Icc (0:ℝ) a,∀h∈Set.Ioo (0:ℝ) δ,deriv (pressure K) h≤B*tanh h

def subcriticalBound (Kc:ℝ) : Prop := ∀a:ℝ,0≤a→a<Kc→∃B:ℝ,
  ∀K∈Set.Icc (0:ℝ) a,∀N:ℕ,window K N ≤ B

theorem windowBound (K B δ:ℝ) (N:ℕ) (hk:0≤K) (d:0<δ)
    (r:∀h∈Set.Ioo (0:ℝ) δ,deriv (pressure K) h≤B*tanh h) : window K N≤B := by
  let f (h:ℝ) := ∑j∈range (N+1),physicalMom K j*(1/cosh h^2)^j
  have c : Continuous f := by
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul ((continuous_const.div (continuous_cosh.pow 2)
      (fun h=>pow_ne_zero _ (cosh_pos h).ne')).pow i)
  have t : Tendsto f (𝓝[>] 0) (𝓝 (window K N)) := by
    rw [show window K N=f 0 by simp [window,f]]
    exact (c.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto t
  filter_upwards [Ioo_mem_nhdsWithin_Ioi (show (0:ℝ)∈Set.Ico 0 δ from ⟨le_rfl,d⟩)]
    with h hh
  have u : 0<tanh h := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr hh.1) (cosh_pos h)
  have b := r h hh
  rw [(pressureDerivative _ _ hk hh.1).deriv,mul_comm B] at b
  apply le_trans _ (le_of_mul_le_mul_left b u)
  have w := fieldRange h hh.1
  exact sum_le_tsum _ (fun i _=>mul_nonneg (momentIcc _ hk i).1 (pow_nonneg w.1.le i))
    (magSummable _ (momentIcc _ hk) _ ⟨w.1.le,w.2⟩)

theorem belowFromRegular (Kc:ℝ) (reg:regularBelow Kc) : subcriticalBound Kc := by
  intro a ap ac
  obtain ⟨B,δ,b,g⟩ := reg a ap ac
  exact ⟨B,fun K k N=>windowBound K B δ N k.1 b (g K k)⟩

#print axioms windowBound
#print axioms belowFromRegular

end Audit228
end
