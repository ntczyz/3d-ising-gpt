import TreeTripod132
import WalkRealRod131
import Mathlib.Analysis.SpecificLimits.Basic

namespace TreeRealRatio132
open WalkConvergence131
open Filter
noncomputable section

def discr (w : ℝ) := (1-w^4)^2+4*w^6
def plus (w : ℝ) := (1+w^4+Real.sqrt (discr w))/2
def minus (w : ℝ) := (1+w^4-Real.sqrt (discr w))/2
def ratio (w : ℝ) (n : Nat) := q w (n+1)/q w n
def port (w : ℝ) (n : Nat) := (w^2*A w n+B w n)/q w n
def portLimit (w : ℝ) := 1-(1-w^2)/plus w

theorem roots (w : ℝ) : plus w+minus w=1+w^4 ∧ plus w*minus w=b w := by
  have sq := Real.sq_sqrt (show 0≤discr w by unfold discr; positivity)
  unfold plus minus b
  constructor
  · ring
  · unfold discr at sq ⊢
    nlinarith only [sq]

theorem plus_one (w : ℝ) (hw : 0≤w) (small : w≤1) : 1≤plus w := by
  have w4 := pow_le_one 4 hw small
  have cap : (1-w^4)^2≤discr w := by unfold discr; linarith only [pow_nonneg hw 6]
  have lower := Real.sqrt_le_sqrt cap
  rw [Real.sqrt_sq (by linarith only [w4])] at lower
  unfold plus
  linarith

theorem qpos (w : ℝ) (n : Nat) (hw : 0≤w) : 0<q w n :=
  lt_of_lt_of_le zero_lt_one (q_one_le w n hw)

theorem ratio_one (w : ℝ) (n : Nat) (hw : 0≤w) : 1≤ratio w n := by
  apply (le_div_iff (qpos w n hw)).mpr
  rw [one_mul,states w (n+1),stepA]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun s _ => by
    split <;> positivity)

theorem ratio_step (w : ℝ) (n : Nat) (hw : 0≤w) :
    ratio w (n+1)=1+w^4-b w/ratio w n := by
  rw [ratio,ratio,show n+1+1=n+2 by omega,recurrence w n]
  field_simp [(qpos w n hw).ne',(qpos w (n+1) hw).ne']

theorem contract (w : ℝ) (n : Nat) (hw : 0≤w) (small : w≤1) :
    |ratio w (n+1)-plus w| ≤ (4/27:ℝ)*|ratio w n-plus w| := by
  have r1 := ratio_one w n hw
  have l1 := plus_one w hw small
  have rp : 0<ratio w n := by linarith only [r1]
  have lp : 0<plus w := by linarith only [l1]
  have β := b_bounds w hw small
  have root : plus w=1+w^4-b w/plus w := by
    rw [←(roots w).1,←(roots w).2]
    field_simp [lp.ne']
  have step : ratio w (n+1)-plus w=b w/(ratio w n*plus w)*(ratio w n-plus w) := by
    rw [ratio_step w n hw]
    nth_rw 1 [root]
    field_simp [lp.ne',rp.ne']
    ring
  rw [step,abs_mul,abs_of_nonneg (div_nonneg β.1 (mul_nonneg rp.le lp.le))]
  have cap : b w/(ratio w n*plus w)≤4/27 :=
    (div_le_self β.1 (by nlinarith only [mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr l1),r1,l1])).trans β.2
  exact mul_le_mul_of_nonneg_right cap (abs_nonneg _)

theorem rate (w : ℝ) (n : Nat) (hw : 0≤w) (small : w≤1) :
    |ratio w n-plus w|≤(4/27:ℝ)^n*|ratio w 0-plus w| := by
  induction n with
  | zero => simp
  | succ n ih =>
    exact (contract w n hw small).trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by rw [pow_succ]; ring))

theorem tends (w : ℝ) (hw : 0≤w) (small : w≤1) :
    Tendsto (ratio w) atTop (nhds (plus w)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  have tail := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤4/27) (by norm_num)).mul_const
    (|ratio w 0-plus w|)
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n => rate w n hw small) (by simpa using tail)

theorem port_succ (w : ℝ) (n : Nat) (hw : 0≤w) : port w (n+1)=1-(1-w^2)/ratio w n := by
  have idn := states w (n+1)
  rw [stepA] at idn
  rw [port,stepA,ratio]
  field_simp [(qpos w n hw).ne',(qpos w (n+1) hw).ne']
  linarith only [idn]

theorem port_tends (w : ℝ) (hw : 0≤w) (small : w≤1) :
    Tendsto (port w) atTop (nhds (portLimit w)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have lp := plus_one w hw small
  simpa only [port_succ w _ hw,portLimit] using
    (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=1-w^2)).div (tends w hw small) (by linarith only [lp]))

theorem row (w : ℝ) (n : Nat) : TreeTripod132.row w n=(A w n,B w n) := by
  induction n with
  | zero =>
    have emp : RodTransfer131.rod 0=∅ := by decide
    simp [TreeTripod132.row,A,B,emp,(CubicSupport131.ground ∅).mpr rfl]
  | succ n ih => rw [TreeTripod132.row,ih,stepB,stepA,states w n]

def actual (w : ℝ) (a b c : Nat) := TreeGluing132.part w (TripodFamily131.arms a b c)
def vertex (x y z : ℝ) := 1+x*y*z
theorem normalized (w : ℝ) (a b c : Nat) (hw : 0<w) :
    actual w a b c/(q w a*q w b*q w c)=vertex (port w a) (port w b) (port w c) := by
  rw [actual,TreeTripod132.tripod w hw.ne' a b c]
  simp only [row,←states,vertex,port]
  field_simp [(qpos w a hw.le).ne',(qpos w b hw.le).ne',(qpos w c hw.le).ne']

theorem independent_limit (w : ℝ) (hw : 0<w) (small : w≤1) {a b c : Nat → Nat}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) (hc : Tendsto c atTop atTop) :
    Tendsto (fun n => actual w (a n) (b n) (c n)/(q w (a n)*q w (b n)*q w (c n)))
      atTop (nhds (1+portLimit w^3)) := by
  simp only [normalized _ _ _ _ hw,vertex]
  have lim := port_tends w hw.le small
  have h := tendsto_const_nhds (x:=(1:ℝ)) |>.add (((lim.comp ha).mul (lim.comp hb)).mul (lim.comp hc))
  convert h using 2; ring

theorem port_nonneg (w : ℝ) (n : Nat) (hw : 0≤w) : 0≤port w n := by
  have a : 0≤A w n := Finset.sum_nonneg (fun s _ => by split <;> positivity)
  have b : 0≤B w n := Finset.sum_nonneg (fun s _ => by split <;> positivity)
  exact div_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) a) b) (qpos w n hw).le

theorem limit_nonneg (w : ℝ) (hw : 0≤w) (small : w≤1) : 0≤portLimit w :=
  ge_of_tendsto' (port_tends w hw small) (fun n => port_nonneg w n hw)

theorem port_zero (w : ℝ) : port w 0=w^2 := by
  have emp : RodTransfer131.rod 0=∅ := by decide
  simp [port,A,B,emp,(initial w).1,(CubicSupport131.ground ∅).mpr rfl]

def cubeRatio (w : ℝ) (n : Nat) :=
  actual w n n n*(actual w n 0 0)^3/((actual w n n 0)^3*actual w 0 0 0)

def correction (w t : ℝ) :=
  (1+t^3)*(1+t*w^4)^3/((1+t^2*w^2)^3*(1+w^6))

theorem finite_corner (w : ℝ) (n : Nat) (hw : 0<w) :
    cubeRatio w n=correction w (port w n) := by
  have split (a b c : Nat) := (div_eq_iff (mul_ne_zero (mul_ne_zero (qpos w a hw.le).ne'
    (qpos w b hw.le).ne') (qpos w c hw.le).ne')).mp (normalized w a b c hw)
  rw [cubeRatio,split,split,split,split,port_zero,(initial w).1]
  unfold correction vertex
  rw [←mul_div_mul_right ((1+port w n^3)*(1+port w n*w^4)^3)
    ((1+port w n^2*w^2)^3*(1+w^6)) (pow_ne_zero 6 (qpos w n hw.le).ne')]
  congr 1 <;> ring

theorem corner_limit (w : ℝ) (hw : 0<w) (small : w≤1) :
    Tendsto (cubeRatio w) atTop (nhds (correction w (portLimit w))) := by
  have lim := port_tends w hw.le small
  have cont : ContinuousAt (correction w) (portLimit w) := by
    unfold correction
    fun_prop (disch := positivity)
  exact (cont.tendsto.comp lim).congr (fun n => (finite_corner w n hw).symm)

#print axioms independent_limit
#print axioms corner_limit
end
end TreeRealRatio132
