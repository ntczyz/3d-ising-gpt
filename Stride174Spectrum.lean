import Stride174Free
import NoEquation148
namespace Stride174
open InverseLimit148 Isotropic148 BoundaryJet148 Finset Filter
open scoped BigOperators Topology
noncomputable section
variable {w r : ℕ}

/-- Residue w-i, with d=w+1. Forward and inverse moments run in opposite orders. -/
def thin (s : Spectrum) (i : Fin (w+1)) : Spectrum where
  atoms := s.atoms
  val := fun k => s.val k ^ (w+1)
  wt := fun k => s.wt k * s.val k ^ (w-i.val)
  pos := fun k hk => pow_pos (s.pos k hk) _
  unit := fun k hk => pow_le_one _ (s.pos k hk).le (s.unit k hk)
  nonneg := fun k hk => mul_nonneg (s.nonneg k hk) (pow_pos (s.pos k hk) _).le
  mass := le_trans (sum_le_sum (fun k hk => mul_le_of_le_one_right
    (s.nonneg k hk) (pow_le_one _ (s.pos k hk).le (s.unit k hk)))) s.mass

theorem forward_thin (s : Spectrum) (i : Fin (w+1)) (n : ℕ) :
    moment (thin s i) n = moment s ((w+1)*n+(w-i.val)) := by
  simp only [moment,avg,thin,pow_add,pow_mul,mul_assoc]
  exact sum_congr rfl (fun _ _ => by ring)

theorem reverse_thin (s : Spectrum) (i : Fin (w+1)) (n : ℕ) :
    invMoment (thin s i) (n+1) = invMoment s ((w+1)*n+i.val+1) := by
  simp only [invMoment,avg,thin,←inv_pow,←pow_mul,mul_assoc]
  apply sum_congr rfl
  intro k hk
  have he : (w+1)*(n+1)=w-i.val+((w+1)*n+i.val+1) := by rw [Nat.mul_succ];omega
  rw [he,pow_add,inv_pow,←mul_assoc (s.val k ^ (w-i.val)),mul_inv_cancel (pow_pos (s.pos k hk) _).ne',one_mul]

theorem limits_thin (μ : ℕ → Spectrum) (h : ordinary_limits μ) (i : Fin (w+1)) :
    ordinary_limits (fun l => thin (μ l) i) := by
  intro k
  simp only [forward_thin]
  exact h _

theorem stride_jet (μ : ℕ → Spectrum) (limits : ordinary_limits μ)
    (b : ℕ → ℝ) (h : ∀ n, Tendsto (fun l => invMoment (μ l) n) atTop (𝓝 (b n)))
    (pos : 0 < b 1) (ij : Idx w r) (g : DataSeq)
    (hg : ∀ k, Tendsto (fun l => obs (thin (μ l) ij.1) ij.2.val 0 k) atTop (𝓝 (g k))) :
    Jet (fun k => g k / b 1) (sectionJet (ThermoTail148.normalized b) w r ij) := by
  obtain ⟨c,hc⟩ := limits_thin μ limits ij.1 0
  let v : ℕ → ℝ := fun n => if n=0 then c else b ((w+1)*(n-1)+ij.1.val+1)
  have hv (n : ℕ) : Tendsto (fun l => invMoment (thin (μ l) ij.1) n) atTop (𝓝 (v n)) := by
    cases n with
    | zero => simpa [v,invMoment,moment,avg] using hc
    | succ n => simpa only [v,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,reverse_thin]
                  using h ((w+1)*n+ij.1.val+1)
  refine ⟨fun n k => rest v g ij.2.val n k / b 1,rfl,?_,?_⟩
  · intro n
    refine ⟨KernelJet148.liftOp (KernelJet148.envelope n) ij.2.val 0 * v (n+1) / b 1,fun k => ?_⟩
    rw [abs_div,abs_of_pos pos]
    apply div_le_div_of_nonneg_right _ pos.le
    exact le_of_tendsto_of_tendsto'
      (rest_limit _ _ hv ij.2.val g hg n k).abs
      ((hv (n+1)).const_mul _) (fun l => sample_bound _ ij.2.val n k)
  · intro n k
    dsimp only
    rw [rest,sectionJet,PowerSeries.coeff_mk,ThermoTail148.normalized,
      show v (n+1)=b ((w+1)*n+ij.1.val+1) by simp [v]]
    have := xne k
    field_simp
    ring

#print axioms forward_thin
#print axioms reverse_thin
#print axioms stride_jet
end
end Stride174
