import PrefixRev229Isotherm
import PrefixRev229FastAxis
open IsingPort Cubic Cubic.Spatial ColumnAudit Filter Topology Real
noncomputable section
namespace Rev229

def Rapid (S : Moments) : Prop :=
  ∃ d H : ℝ, 1 < d ∧ ∀ j : ℕ, 1 ≤ j → exp (log j*d)*axial S j ≤ H

theorem readSharp (h : SharpSupply) :
    ∃ S m C, FieldGeometry S m C ∧ Rapid S := by
  obtain ⟨F,hf,S,fr,s,axc,d,H,v,g⟩ := h
  obtain ⟨e⟩ := readable F hf
  obtain ⟨m,C,y⟩ := unpackAxes hf fr s axc e
  rw [e.lt,e.one] at v
  refine ⟨_,m,C,y,e.map d,e.map H,v,?_⟩
  intro j hj
  have a : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from hj)
  obtain ⟨x,hx⟩ := e.map.surjective (log j)
  have ex : F.exp x = F.natural j := by
    apply e.map.injective
    rw [e.exp,hx,exp_log a,e.natural]
  have w := g j hj x ex
  rwa [e.le,e.mul,e.exp,e.mul,hx,e.axial] at w

theorem strictLogRatio {S : Moments} {m : ℕ → ℝ} {C P : ℝ}
    (g : FieldGeometry S m C) (f : Rapid S) (hp : 0 < P)
    (q : Tendsto (fun r => axial S (2*r) / axial S r) atTop (𝓝 P)) :
    log P < -log 2 := by
  obtain ⟨d,H,hd,a⟩ := f
  have pos (j : ℕ) : 0 < axial S j := (sq_pos_of_pos (g.m_pos j)).trans_eq (g.m_square j)
  have l := mean_log_of_ratio (fun k => show 0 < Cubic.Spatial.g S k from pos _) hp (dyadic_axial q)
  have e : log P + log 2*d ≤ 0 := by
    apply le_of_tendsto_of_tendsto (l.add_const (log 2*d)) (tendsto_const_div_atTop_nhds_zero_nat (log H))
    filter_upwards [eventually_gt_atTop 0] with k hk
    have z := log_le_log (mul_pos (exp_pos _) (pos _)) (a _ (cubeIndex k))
    rw [log_mul (exp_pos _).ne' (pos _).ne',log_exp,Nat.cast_pow,log_pow] at z
    push_cast at z
    have v : 0 < (k:ℝ) := by positivity
    have t := div_le_div_of_nonneg_right z v.le
    rw [add_div,mul_assoc,mul_div_cancel_left₀ _ v.ne'] at t
    rw [Cubic.Spatial.g, add_comm]
    exact t
  have w := mul_lt_mul_of_pos_left hd (log_pos (by norm_num : (1:ℝ)<2))
  linarith only [w,e]

#print axioms readSharp
#print axioms strictLogRatio

end Rev229
