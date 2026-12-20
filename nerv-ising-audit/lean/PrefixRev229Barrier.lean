import EnergyFull
open Cubic ColumnEnergy ColumnAudit Real Filter Topology Set
noncomputable section
namespace Rev229

def multiplier (K : ℝ) := K + (3*exp (-(12*(K+1))))⁻¹

theorem multiplierPos {K : ℝ} (p : 0 < K) : 0 < multiplier K := by
  unfold multiplier
  positivity

theorem removeGain {K h : ℝ} (p : 0 < K) (v : 0 < h) (s : h ≤ 1)
    (l : h / rightMag K h ≤ K*energyGain K h + gain K h) :
    h ≤ multiplier K * energyGain K h * rightMag K h := by
  have a := local_bound p v (show h ≤ 6 by linarith)
  have w : 0 < 3*exp (-(12*(K+1))) := by positivity
  have b := mul_le_mul_of_nonneg_left a (inv_pos.mpr w).le
  rw [← mul_assoc,inv_mul_cancel₀ w.ne',one_mul] at b
  apply (div_le_iff₀ (rightMag_pos p.le v)).mp
  rw [multiplier,add_mul]
  exact l.trans (add_le_add le_rfl b)

theorem barrierPair {K C h : ℝ} (p : 0 < K) (v : 0 < h) (s : h ≤ 1)
    (l : h / rightMag K h ≤ K*energyGain K h + gain K h)
    (r : energyGain K h ≤ C * rightMag K h ^ 2) :
    h ≤ multiplier K * C * rightMag K h ^ 3 := by
  have a := mul_le_mul_of_nonneg_left r (multiplierPos p).le
  refine (removeGain p v s l).trans ((mul_le_mul_of_nonneg_right a
    (rightMag_pos p.le v).le).trans_eq ?_)
  ring

theorem barrierLogs {K C h : ℝ} (p : 0 < K) (v : 0 < h) (s : h < 1) (c : 0 < C)
    (l : h / rightMag K h ≤ K*energyGain K h + gain K h)
    (r : energyGain K h ≤ C * rightMag K h ^ 2) :
    log C / log h + 2 * powerIndex (rightMag K) h ≤ powerIndex (energyGain K) h ∧
    log (multiplier K) / log h + powerIndex (energyGain K) h +
        powerIndex (rightMag K) h ≤ 1 := by
  have m := rightMag_pos p.le v
  have b := ColumnEnergy.gain_pos p v
  have d := log_neg v s
  have a := log_le_log v (removeGain p v s.le l)
  rw [log_mul (mul_pos (multiplierPos p) b).ne' m.ne',
    log_mul (multiplierPos p).ne' b.ne'] at a
  have e := log_le_log b r
  rw [log_mul c.ne' (pow_ne_zero _ m.ne'),log_pow] at e
  push_cast at e
  unfold powerIndex
  constructor
  · rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonpos_of_le d.le e
  · rw [← add_div,← add_div]
    simpa only [div_self d.ne] using div_le_div_of_nonpos_of_le d.le a

#print axioms multiplierPos
#print axioms removeGain
#print axioms barrierPair
#print axioms barrierLogs

end Rev229
