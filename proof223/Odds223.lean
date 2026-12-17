import Quad223
set_option autoImplicit false
namespace Field223
noncomputable section
def win (a : ℝ) := a/(1+a)
def rise (a b : ℝ) := (1+a)/(1+b)
def mass (a b : ℝ) := (1+a)*b/(1+b)^2
def minor (a b : ℝ) := (1-b/a)*(1-1/(a*b))*win a
def residual (a b U V W T : ℝ) := rise a (1/b)*(W-U)+rise a b*(T-U)-(V-U)

variable {a b c d : ℝ}

theorem factor (j : 0<a) (k : 0<b) : 1/win a-1/mass a b=minor a b := by
  unfold minor win mass
  field_simp
  ring

theorem positiveOdds (h : 1≤a) (u : 0<b) (p : 0≤minor a b) : b≤a ∧ 1≤a*b := by
  have r : 0≤(a-b)*(a*b-1) := by
    have z : minor a b*(a*b*(1+a))=(a-b)*(a*b-1) := by
      unfold minor win
      field_simp
      ring
    rw [←z]
    exact mul_nonneg p (by positivity)
  have t : b≤a*b := le_mul_of_one_le_left u.le h
  constructor
  · by_contra! q
    exact (not_lt.mpr r) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  · by_contra! q
    exact (not_lt.mpr r) (mul_neg_of_pos_of_neg (by linarith) (by linarith))

theorem grow (j : 0<a) (k : 0<b) (l : 0<d) (s : a≤c) (q : b≤a) (t : 1≤a*b)
    (r : a*d≤b*c) (g : a*b≤c*d) :
    minor a b≤minor c d ∧ rise a b≤rise c d ∧ rise a (1/b)≤rise c (1/d) := by
  have i := j.trans_le s
  have h : d/c≤b/a := (div_le_div_iff i j).mpr (by linarith)
  have m : 0≤1-b/a := sub_nonneg.mpr ((div_le_one j).mpr q)
  have p : 0≤1-1/(a*b) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr t)
  have f : win a≤win c := by unfold win;rw [div_le_div_iff (by positivity) (by positivity)];linarith
  have z : 0≤win a := by unfold win; positivity
  have N : 1-b/a≤1-d/c := sub_le_sub_left h _
  have D : 1-1/(a*b)≤1-1/(c*d) := sub_le_sub_left (one_div_le_one_div_of_le (by positivity) g) _
  refine ⟨mul_le_mul (mul_le_mul N D p (m.trans N)) f z (mul_nonneg (m.trans N) (p.trans D)),?_,?_⟩
  · have w : d≤b+(c-a) := by
      apply (mul_le_mul_left j).mp
      linarith only [r,mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr q)]
    unfold rise
    rw [div_le_div_iff (by positivity) (by positivity)]
    linarith only [w,r]
  · unfold rise
    rw [div_le_div_iff (by positivity) (by positivity)]
    have w : b≤d+(c-a)*b*d := by
      apply (mul_le_mul_left i).mp
      linarith only [g, mul_nonneg (sub_nonneg.mpr s)
        (mul_nonneg k.le (sub_nonneg.mpr (t.trans g)))]
    field_simp
    rw [div_le_div_iff l k]
    linarith only [g,w]

#print axioms factor
#print axioms positiveOdds
#print axioms grow
end
end Field223
