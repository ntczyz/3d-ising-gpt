import PrefixRev229Integrate
import PrefixRev229Coord

open Cubic Cubic.Spatial Filter Topology Real ColumnAudit
noncomputable section
namespace Rev229

theorem toBulk {K h z : ℝ} {R r : ℕ} (hK : 0 < K) (hh : 0 < h) (hr : R ≤ r)
    (a : Holds K z r R) : h * (R:ℝ)^3 * (z-(rightMag K h)^2) ≤ 2 * rightMag K h := by
  have lim := ABF.field_sec_right hK.le h
  apply le_of_tendsto_of_tendsto (((lim.pow 2).const_sub z).const_mul (h * (R:ℝ)^3))
    (lim.const_mul 2)
  filter_upwards [self_mem_nhdsWithin] with b hb
  have f := ABF.sec_volume hK.le h b
  apply le_of_tendsto_of_tendsto (((f.pow 2).const_sub z).const_mul (h * (R:ℝ)^3))
    (f.const_mul 2)
  filter_upwards [eventually_gt_atTop (2*r+1)] with N hN
  let : NeZero N := ⟨by omega⟩
  exact secantGroup hK hh hr hN a hb

variable {S : Moments} {m : ℕ → ℝ} {C : ℝ}

theorem freePairLimit (g : FieldGeometry S m C) (u : Fin 3 → ℕ) :
    Tendsto (fun r => openPair onset r (offset u)) atTop (𝓝 (S 2 (sites2 u))) := by
  have f := physical g.limits 2 (sites2 u)
  simp only [Fin.prod_univ_two] at f
  exact f

theorem clustersHold (g : FieldGeometry S m C) {R : ℕ} (r : 1 ≤ R) :
    ∃ k : ℕ, R ≤ k ∧ Holds onset ((m R)^2 / (18*C^2)) k R := by
  have c := zero_lt_one.trans_le g.C_one
  have e (x : Cluster R) :
      ∀ᶠ k in atTop, (m R)^2 / (18*C^2) ≤ openPair onset k (loc x) := by
    let u := fun i => (x i).val
    have le : walkLength u ≤ 3*R := by
      have a := (x 0).isLt
      have b := (x 1).isLt
      have d := (x 2).isLt
      dsimp [walkLength,u]
      omega
    have y := (distantMass g r le).trans
      (mul_le_mul_of_nonneg_left (g.pair u) (by positivity))
    have f : (m R)^2 / (18*C^2) < S 2 (sites2 u) := by
      rw [div_lt_iff₀ (by positivity : 0 < 18*C^2)]
      linarith only [y,sq_pos_of_pos (g.m_pos R)]
    exact ((freePairLimit g u).eventually (lt_mem_nhds f)).mono (fun _ he => le_of_lt he)
  exact ((eventually_ge_atTop R).and (eventually_all.mpr e)).exists

theorem bulkLower (g : FieldGeometry S m C) {R : ℕ} (r : 1 ≤ R) {h : ℝ} (hh : 0 < h) :
    h*(R:ℝ)^3*((m R)^2 / (18*C^2) - rightMag onset h ^ 2) ≤ 2 * rightMag onset h := by
  obtain ⟨k,hk,a⟩ := clustersHold g r
  exact toBulk onset_pos hh hk a

#print axioms toBulk
#print axioms freePairLimit
#print axioms clustersHold
#print axioms bulkLower

end Rev229
