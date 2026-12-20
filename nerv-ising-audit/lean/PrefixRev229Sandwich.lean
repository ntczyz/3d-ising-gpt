import PrefixRev229Bulk
import PrefixRev229Patch

open Cubic Cubic.Spatial Filter Topology Real ColumnAudit
noncomputable section
namespace Rev229

variable {S : Moments} {m : ℕ → ℝ} {C : ℝ} {R : ℕ}

theorem pivotNorm (g : FieldGeometry S m C) (r : 1 ≤ R) :
    pivot m R * (R:ℝ)^3 * m R = 1 := by
  have p : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R from r)
  rw [pivot,mul_assoc,one_div,inv_mul_cancel₀ (mul_pos (pow_pos p _) (g.m_pos R)).ne']

theorem ratioFloor (g : FieldGeometry S m C) (r : 1 ≤ R) :
    m R ≤ 54*C^2 * rightMag onset (pivot m R) := by
  have c := zero_lt_one.trans_le g.C_one
  have x := g.m_pos R
  have h := pivotPos g r
  have y := rightMag_pos onset_pos.le h
  have a := bulkLower g r h
  have v := mul_le_mul_of_nonneg_right a x.le
  rw [mul_right_comm _ _ (m R),pivotNorm g r,one_mul] at v
  by_cases b : m R ≤ rightMag onset (pivot m R)
  · have k : 1 ≤ 54*C^2 := by nlinarith only [g.C_one]
    exact b.trans (le_mul_of_one_le_left y.le k)
  have t := mul_le_mul_of_nonneg_left (not_le.mp b).le y.le
  have u : (m R)^2 / (18*C^2) ≤ 3*m R * rightMag onset (pivot m R) := by
    linarith only [t,v]
  rw [div_le_iff₀ (by positivity : 0 < 18*C^2)] at u
  apply le_of_mul_le_mul_left _ x
  linarith only [u]

theorem profileAnti (g : FieldGeometry S m C) : Antitone m := by
  intro i j h
  have a := g.anti h
  rw [←g.m_square,←g.m_square] at a
  exact le_of_not_gt (fun p => a.not_gt (pow_lt_pow_left₀ p (g.m_pos i).le (by decide : 2 ≠ 0)))

theorem ratioCeiling (g : FieldGeometry S m C) (r : 1 ≤ R) :
    rightMag onset (pivot m R) ≤ (2*C+1880*(span m C)^2)*m R := by
  have c := zero_lt_one.trans_le g.C_one
  have h := pivotPos g r
  have a := radialMagnet (R := R) (spanUnit g r) (fun j hj => spanRow g hj) h
  have b := (g.middle R).trans (mul_le_mul_of_nonneg_left
    (profileAnti g (Nat.le_succ R)) c.le)
  have j : 234*(R:ℝ)+1 ≤ 235*R := by
    have v : (1:ℝ) ≤ R := by exact_mod_cast r
    linarith only [v]
  let U := span m C * R * m R
  have f := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right j (sq_nonneg U))
    (show 0 ≤ 8*pivot m R by positivity)
  have eq := congrArg (fun t => t*(span m C)^2*m R) (pivotNorm g r)
  dsimp [U] at f
  linarith only [a,b,f,eq]

theorem sampleScale (g : FieldGeometry S m C) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧ ∀ R : ℕ, 1 ≤ R →
      m R ≤ D*rightMag onset (pivot m R) ∧ rightMag onset (pivot m R) ≤ E*m R := by
  have p := zero_lt_one.trans_le g.C_one
  exact ⟨54*C^2,2*C+1880*(span m C)^2,by positivity,by positivity,
    fun _ r => ⟨ratioFloor g r,ratioCeiling g r⟩⟩

#print axioms pivotNorm
#print axioms ratioFloor
#print axioms profileAnti
#print axioms ratioCeiling
#print axioms sampleScale

end Rev229
