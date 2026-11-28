import PairGeometry130
import PairLower130
import CofinalBox130

namespace PairBox130
open scoped BigOperators
open RectGas130 RectMono130 PairGeometry130
open Filter
noncomputable section

theorem physical (l : Nat) (w : ℝ) :
    centerCorr (l+1) w=PairLower130.corr (E l) (L l) (R l) (first l) (second l) w := by
  simp only [centerCorr,freeCorr,spin_observable _ _ _ _ (mark_valid (l+1)) w,
    spin_weight,PairLower130.corr,PairLower130.weight,PairLower130.energy,PairLower130.cut]
  rfl

theorem finite (l : Nat) (w : ℝ) (hw : 0<w) (h1 : w≤1) :
    4*w^6/(1+2*w^6+w^10)≤1-centerCorr (l+1) w := by
  rw [physical]
  apply PairLower130.graph_bound (E l) (L l) (R l) (first l) (second l) (points_ne l) w hw h1
  · rw [PairLower130.joint,joint_set,Finset.card_singleton]
  · rw [PairLower130.outer,left_set,left_card]
  · rw [PairLower130.outer,right_set,right_card]

theorem infinite (w : ℝ) (hw : 0<w) (h1 : w≤1) :
    4*w^6/(1+2*w^6+w^10)≤1-centerLimit w := by
  have h := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (center_tendsto hw h1)
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop (1:Nat)] with l hl
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l≠0)
  exact finite n w hw h1

theorem cubic (w : ℝ) (hw : 0<w) (h1 : w≤1) :
    4*w^6/(1+2*w^6+w^10)≤1-FreeState105.correlation (coupling w) 1 := by
  rw [←CofinalBox130.true_limit hw h1]
  exact infinite w hw h1

end
end PairBox130
