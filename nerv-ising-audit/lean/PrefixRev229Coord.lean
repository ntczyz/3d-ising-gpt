import PrefixRev229Geometry

open Cubic Cubic.Spatial Filter Topology Real
noncomputable section
namespace Rev229
variable {S : Moments} {m : ℕ → ℝ} {C : ℝ}

def span (m : ℕ → ℝ) (C : ℝ) := C^2 + C / m 1
def pivot (m : ℕ → ℝ) (R : ℕ) := 1 / ((R:ℝ)^3 * m R)

theorem spanSize (g : FieldGeometry S m C) : 1 ≤ span m C := by
  have c := zero_lt_one.trans_le g.C_one
  have u := div_pos c (g.m_pos 1)
  unfold span
  nlinarith only [u,g.C_one]

theorem pivotPos (g : FieldGeometry S m C) {R : ℕ} (r : 1 ≤ R) :
    0 < pivot m R := by
  have v : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R from r)
  exact one_div_pos.mpr (mul_pos (pow_pos v _) (g.m_pos R))

theorem spanUnit (g : FieldGeometry S m C) {R : ℕ} (r : 1 ≤ R) :
    1 ≤ span m C * R * m R := by
  have a := g.scale 1 R le_rfl r
  rw [Nat.cast_one,one_mul] at a
  have p := g.m_pos 1
  have q := g.m_pos R
  have b : 1 ≤ C/m 1 * R * m R := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ p,one_mul]
    exact a
  unfold span
  linarith only [b,mul_nonneg (mul_nonneg (sq_nonneg C)
    (Nat.cast_nonneg (α:=ℝ) R)) q.le]

theorem spanRow (g : FieldGeometry S m C) {r R : ℕ} (h : r < R) :
    ((r:ℝ)+1)*Plus.central onset 0 r ≤ span m C * R * m R := by
  have c := zero_lt_one.trans_le g.C_one
  have v := mul_le_mul_of_nonneg_left (g.middle r) (show 0 ≤ (r:ℝ)+1 by positivity)
  have a := mul_le_mul_of_nonneg_left (g.scale (r+1) R (by omega) h) c.le
  rw [Nat.cast_succ] at a
  have n := mul_nonneg (mul_nonneg (div_pos c (g.m_pos 1)).le
    (Nat.cast_nonneg (α:=ℝ) R)) (g.m_pos R).le
  unfold span
  linarith only [v,a,n]

theorem distantMass (g : FieldGeometry S m C) {R : ℕ} (r : 1 ≤ R)
    {n : ℕ} (c : n ≤ 3*R) :
    (m R)^2 ≤ 9*C^2 * axial S n := by
  have cmp := g.scale R (3*R) r (by omega)
  push_cast at cmp
  have p : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R from r)
  have b : m R ≤ 3*C * m (3*R) := by
    apply le_of_mul_le_mul_left _ p
    linarith only [cmp]
  have k := pow_le_pow_left₀ (g.m_pos R).le b 2
  rw [mul_pow,g.m_square (3*R)] at k
  linarith only [k,mul_le_mul_of_nonneg_left (g.anti c) (sq_nonneg C)]

#print axioms spanSize
#print axioms pivotPos
#print axioms spanUnit
#print axioms spanRow
#print axioms distantMass

end Rev229
