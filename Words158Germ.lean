import Words158Close
open Matrix Mirror150 Finset Filter
open scoped Matrix BigOperators Topology
noncomputable section
namespace Words158
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem det_cont {M : ℝ → Sq X} (p : ∀ i j, Continuous (fun z => M z i j)) :
    Continuous (fun z => (M z).det) := by
  simp only [Matrix.det_apply']
  apply continuous_finset_sum
  intro σ _
  apply continuous_const.mul
  exact continuous_finset_prod _ (fun i _ => p (σ i) i)

theorem adj_cont {M : ℝ → Sq X} (p : ∀ i j, Continuous (fun z => M z i j))
    (i j : X) : Continuous (fun z => (M z).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply det_cont
  intro a b
  by_cases e : a=j
  · simp only [e,Matrix.updateRow_self]
    exact continuous_const
  · simp only [Matrix.updateRow_ne e]
    exact p a b

theorem germ {P : Sq X} (p : ∀ i j,0<P i j) (F : Sq X) :
    ∀ᶠ z : ℝ in 𝓝 0, 0<tau P (z • F) ∧ ∀ i j,0≤resol P (z • F) i j := by
  let M (z : ℝ) := (1:Sq X) - (z • F)*P
  have m (i j : X) : Continuous (fun z => M z i j) := by
    simp only [M,Matrix.sub_apply,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
    exact continuous_const.sub (continuous_id.mul continuous_const)
  have u : M 0=1 := by simp [M]
  have d : 0<(M 0).det := by rw [u,det_one];exact one_pos
  have e : ∀ᶠ z in 𝓝 (0:ℝ),0<(M z).det :=
    (det_cont m).continuousAt.eventually (lt_mem_nhds d)
  have a : ∀ᶠ z in 𝓝 (0:ℝ),∀ i j,0<(P*(M z).adjugate) i j := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    have c : Continuous (fun z => (P*(M z).adjugate) i j) := by
      simp only [Matrix.mul_apply]
      exact continuous_finset_sum _ (fun k _ => continuous_const.mul (adj_cont m k j))
    have b : 0<(P*(M 0).adjugate) i j := by simpa [u] using p i j
    exact c.continuousAt.eventually (lt_mem_nhds b)
  filter_upwards [e,a] with z ez az
  refine ⟨ez,fun i j => ?_⟩
  change 0≤(P*(M z)⁻¹) i j
  rw [Matrix.inv_def,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul]
  rw [Ring.inverse_eq_inv]
  exact (mul_pos (inv_pos.mpr ez) (az i j)).le

theorem germ_closed {P Q : Sq X} (a : ∀ i j,0<P i j) (b : ∀ i j,0<Q i j)
    (sa : Pᵀ=P) (sb : Qᵀ=Q) {F : Sq X} (sf : Fᵀ=F)
    (G : Sq X) (t : ℝ) :
    ∀ᶠ z : ℝ in 𝓝 0,
      tau (coupled ((1+t)/2) ((1-t)/2) P Q) (block (z • F) (z • G)) =
      (tau P (t • z • F)*tau Q ((-t) • z • F))*
      tau (blend ((1+t)/2) ((1-t)/2) (read P (t • z • F))
        (read Q ((-t) • z • F))) (z • F+z • G) := by
  have u := germ a (t • F)
  have v := germ b ((-t) • F)
  filter_upwards [u,v] with z p q
  rw [smul_comm z t] at p
  rw [smul_comm z (-t)] at q
  exact closed (by ring) p.1 q.1 sa sb (by rw [Matrix.transpose_smul,sf]) p.2 q.2 _

#print axioms germ
#print axioms germ_closed
end Words158
