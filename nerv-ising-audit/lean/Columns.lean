import Switch

open Filter Topology Set
open Cubic
noncomputable section
namespace ColumnAudit

theorem onset_pos : 0 < onset :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 6) onset_bounds.1

theorem gamma_at_onset (γ : ℝ) :
    HasPower (fun t => (inverseResponse (onset-t))⁻¹) (-γ) ↔ agreeAt (gammaSamples onset) γ :=
  gamma_criterion onset_pos (fun _ hK h => subcritical_response hK.le h)

def cut (m : ℕ) : ℕ := 1 + ⌈6 * Real.exp (2 * (m : ℝ))⌉₊

theorem cut_eq (m : ℕ) : resolution ((mesh m)^2) = cut m := by
  have hex : ((mesh m)^2)⁻¹ = Real.exp (2 * (m : ℝ)) := by
    rw [mesh, Real.exp_neg, ← inv_pow, inv_inv, two_mul, Real.exp_add, sq]
  rw [resolution, div_eq_mul_inv, hex, cut, Nat.add_comm]

def four (K h : ℝ) (m : ℕ) :=
  (fieldApprox (K + mesh m) h (cut m) - fieldApprox K h (cut m) -
    (fieldApprox (K + mesh m) 0 (cut m) - fieldApprox K 0 (cut m))) / mesh m

theorem four_eq (K h : ℝ) (m : ℕ) :
    four K h m = energyProbe K h (mesh m) - energyProbe K 0 (mesh m) := by
  simp only [four, energyProbe, evalP, cut_eq, sub_div]

theorem four_limit {K : ℝ} (hK : 0 < K) (h : ℝ) :
    Tendsto (four K h) atTop (𝓝 (energyGain K h)) := by
  have e : four K h = fun m => energyProbe K h (mesh m) - energyProbe K 0 (mesh m) :=
    funext (four_eq K h)
  rw [e]
  exact ((energyProbe_limit hK h).sub (energyProbe_limit hK 0)).comp mesh_limit

theorem four_limit_onset (h : ℝ) :
    Tendsto (four onset h) atTop (𝓝 (energyGain onset h)) :=
  four_limit onset_pos h

def outer (K : ℝ) (j : ℕ) : ℝ :=
  -Real.log (limUnder atTop (four K (mesh j))) / (j : ℝ)

theorem outer_eq {K : ℝ} (hK : 0 < K) (j : ℕ) :
    outer K j = powerIndex (energyGain K) (mesh j) := by
  rw [outer, (four_limit hK _).limUnder_eq, powerIndex, mesh, Real.log_exp, div_neg, neg_div]

theorem outer_of_power {K b : ℝ} (hK : 0 < K) (hE : HasPower (energyGain K) b) :
    Tendsto (outer K) atTop (𝓝 b) := by
  rw [show outer K = powerIndex (energyGain K) ∘ mesh from funext (outer_eq hK)]
  exact hE.2.comp mesh_limit

theorem outer_iff_of_monotone {K b : ℝ} (hK : 0 < K)
    (hm : MonotoneOn (energyGain K) (Ioi 0)) (hp : ∀ h > 0, 0 < energyGain K h) :
    HasPower (energyGain K) b ↔ Tendsto (outer K) atTop (𝓝 b) := by
  constructor
  · exact outer_of_power hK
  intro h
  rw [show outer K = powerIndex (energyGain K) ∘ mesh from funext (outer_eq hK)] at h
  exact ⟨eventually_mem_nhdsWithin.mono hp, (tendsto_log_ratio_iff_exp_neg_nat hm hp).mpr h⟩

#print axioms gamma_at_onset
#print axioms cut_eq
#print axioms four_eq
#print axioms four_limit
#print axioms four_limit_onset
#print axioms outer_eq
#print axioms outer_of_power
#print axioms outer_iff_of_monotone
end ColumnAudit
