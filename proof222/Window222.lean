import Switch221
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
namespace Rays222

noncomputable def step (v x : ℝ) := (x+v)/(1+v*x)

theorem radius (v : ℝ) (a : 0<v) (b : v<1) :
    ∃r : ℝ, v<r ∧ r<1 ∧ step v (v^4*r)=r := by
  let f : ℝ→ℝ := fun r => r*(1+v^5*r)-v^4*r-v
  have p : f v<0 := by
    have w : v^2<1 := by nlinarith
    dsimp [f]
    linarith only [mul_pos (pow_pos a 5) (sub_pos.mpr w)]
  have q : 0<f 1 := by
    have w : v^4<1 := pow_lt_one a.le b (by decide)
    dsimp [f]
    linarith only [mul_pos (sub_pos.mpr b) (sub_pos.mpr w)]
  have g : ContinuousOn f (Set.Icc v 1) :=
    ((continuousOn_id.mul (continuousOn_const.add (continuousOn_const.mul
      continuousOn_id))).sub (continuousOn_const.mul continuousOn_id)).sub continuousOn_const
  obtain ⟨r,k,e⟩ := intermediate_value_Icc b.le g (show (0:ℝ) ∈ Set.Icc (f v) (f 1) from ⟨p.le,q.le⟩)
  refine ⟨r,lt_of_le_of_ne k.1 (by intro t;rw [t,e] at p;exact lt_irrefl _ p),
    lt_of_le_of_ne k.2 (by intro t;rw [←t,e] at q;exact lt_irrefl _ q),?_⟩
  have : 0<r := a.trans_le k.1
  unfold step
  rw [div_eq_iff (by positivity)]
  dsimp [f] at e
  linarith

theorem bridgeWindow (u : ℝ) (a : 0 ≤ u) (b : u ≤ 9/16) :
    0≤1+2*u-2*u^2-6*u^3-4*u^4 := by
  linarith only [b, mul_le_mul_of_nonneg_right b a,
    mul_le_mul_of_nonneg_right b (sq_nonneg u),
    mul_le_mul_of_nonneg_right b (pow_nonneg a 3)]

theorem scaled (u s : ℝ) (a : 0<u) (b : u≤9/16) (c : 0<s)
    (h : u^3*s^2+(1-u^2)*s-1=0) : (1+u)*s^2≤2 := by
  by_contra! bad
  have aux : (1-u)*(1+2*u+2*u^2-(1+u)^2*s)=u^3*((1+u)*s^2-2) := by
    linear_combination -(1+u)*h
  have more : (1+u)^2*s < 1+2*u+2*u^2 := by
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ (show 0≤1-u by linarith)
    rw [aux]
    exact mul_pos (by positivity) (sub_pos.mpr bad)
  have v := mul_self_lt_mul_self (show 0≤(1+u)^2*s by positivity) more
  linarith only [v, bridgeWindow _ a.le b,
    mul_lt_mul_of_pos_left bad (show 0<(1+u)^3 by positivity)]

theorem window (v r : ℝ) (a : 0<v) (b : v≤3/4) (c : 0<r)
    (h : step v (v^4*r)=r) : r^2*(1+v^2)≤2*v^2 := by
  unfold step at h
  rw [div_eq_iff (by positivity)] at h
  have j : (v^2)^3*(r/v)^2+(1-(v^2)^2)*(r/v)-1=0 := by
    field_simp [a.ne']
    linear_combination -(v^2)*h
  have k := scaled (v^2) (r/v) (by positivity) (by nlinarith) (by positivity) j
  rw [div_pow,←mul_div_assoc,div_le_iff (by positivity)] at k
  rwa [mul_comm (r^2)]

#print axioms radius
#print axioms bridgeWindow
#print axioms scaled
#print axioms window
end Rays222
