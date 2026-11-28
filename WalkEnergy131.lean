import WalkRealRod131
import GraphWeight131
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Normed

namespace WalkEnergy131
open scoped BigOperators
open WalkConvergence131 CubicSupport131
open RodTransfer131 (rod)
open Filter
noncomputable section

def numerator (w : ℝ) (n : Nat) := ∑ s∈(rod n).powerset,(per s:ℝ)*w^per s
def mean (w : ℝ) (n : Nat) := numerator w n / q w n

theorem rod_card (n : Nat) : (rod n).card=n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [RodTransfer131.rod_step,Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr (RodTransfer131.fresh n)),
      Finset.card_singleton,ih]

theorem mean_bounds (w : ℝ) (n : Nat) (hw : 0≤w) : 0≤mean w n ∧ mean w n≤6*n := by
  have pos : 0<q w n := lt_of_lt_of_le zero_lt_one (q_one_le w n hw)
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun s _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hw _))) pos.le
  · rw [mean,div_le_iff pos,numerator,q,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    have cap := Finset.card_le_card (Finset.mem_powerset.mp hs)
    have bd := GraphWeight131.perimeter_edges s
    rw [rod_card] at cap
    have bound : per s≤6*n := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (pow_nonneg hw _)

theorem q_diff (w : ℝ) (n : Nat) (hw : 0<w) :
    HasDerivAt (fun x => q x n) (numerator w n/w) w := by
  unfold q numerator
  rw [Finset.sum_div]
  apply HasDerivAt.sum
  intro s _
  have step := hasDerivAt_pow (per s) w
  convert step using 1
  cases per s with
  | zero => simp
  | succ j =>
    simp only [Nat.succ_sub_one,pow_succ w j]
    field_simp
    ring

def extra (w : ℝ) (n : Nat) := w^6*b w^(n+1)/q w (n+1)^2
def shiftGain (w : ℝ) (n : Nat) := 2*w*(deriv (fun x => f x n) w)/(f w n)
def slope (w : ℝ) := 4*w^3-6*w^5

theorem derivative_b (w : ℝ) : HasDerivAt b (slope w) w := by
  have h := (hasDerivAt_pow 4 w).mul ((hasDerivAt_const w (1:ℝ)).sub (hasDerivAt_pow 2 w))
  convert h using 1
  unfold slope
  norm_num
  ring

def drift (w : ℝ) (n : Nat) := 6*extra w n+
  (n+1:ℝ)*w^6*(b w)^n*(w*slope w)/q w (n+1)^2-2*extra w n*mean w (n+1)

theorem derivative_factor (w : ℝ) (n : Nat) (hw : 0<w) :
    HasDerivAt (fun x => f x n) (drift w n/w) w := by
  have q0 : q w (n+1)≠0 := by linarith only [q_one_le w (n+1) hw.le]
  have h := (hasDerivAt_const w (1:ℝ)).add
    (((hasDerivAt_pow 6 w).mul ((derivative_b w).pow (n+1))).div ((q_diff w (n+1) hw).pow 2) (pow_ne_zero _ q0))
  have agrees : (fun x => f x n) =ᶠ[nhds w] (fun x => 1+extra x n) := by
    filter_upwards [lt_mem_nhds hw] with x hx
    have e := increment x n hx.le
    unfold extra
    linarith only [e]
  apply (HasDerivAt.congr_of_eventuallyEq _ agrees)
  convert h using 1
  dsimp [drift,extra,mean]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  field_simp [q0,hw.ne']
  ring

theorem gain_eq (w : ℝ) (n : Nat) (hw : 0<w) :
    shiftGain w n=2*drift w n/(f w n) := by
  rw [shiftGain,(derivative_factor w n hw).deriv]
  have e : 2*w*(drift w n/w)=2*drift w n := by field_simp [hw.ne']; ring
  rw [e]

theorem true_rods (w : ℝ) (n : Nat) (hw : 0<w) :
    shiftGain w n=2*(mean w (n+2)-2*mean w (n+1)+mean w n) := by
  have positive (j : Nat) : q w j≠0 := by linarith only [q_one_le w j hw.le]
  have h := ((q_diff w (n+2) hw).mul (q_diff w n hw)).div ((q_diff w (n+1) hw).pow 2)
    (pow_ne_zero _ (positive _))
  rw [shiftGain,show deriv (fun x => f x n) w=_ from h.deriv]
  simp only [f,mean]
  field_simp [positive,hw.ne']
  ring

theorem bounds (w : ℝ) (n : Nat) (hw : 0<w) (w1 : w≤1) :
    0≤extra w n ∧ extra w n≤(4/27:ℝ)^n ∧ 1≤f w n := by
  have β := b_bounds w hw.le w1
  have q1 := q_one_le w (n+1) hw.le
  have sq1 : 1≤q w (n+1)^2 := by nlinarith only [q1,sq_nonneg (q w (n+1)-1)]
  have pos : 0≤extra w n := div_nonneg (mul_nonneg (pow_nonneg hw.le _) (pow_nonneg β.1 _)) (sq_nonneg _)
  have scalar : w^6≤1 := pow_le_one _ hw.le w1
  have factor : b w^(n+1)≤(4/27:ℝ)^n := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg β.1 _) (by linarith only [β.2])).trans (pow_le_pow_left β.1 β.2 _)
  refine ⟨pos,?_,by have h := increment w n hw.le; change 0≤w^6*(b w)^(n+1)/(q w (n+1))^2 at pos; linarith only [h,pos]⟩
  exact (div_le_self (mul_nonneg (pow_nonneg hw.le _) (pow_nonneg β.1 _)) sq1).trans
    ((mul_le_of_le_one_left (pow_nonneg β.1 _) scalar).trans factor)

theorem slope_bound (w : ℝ) (hw : 0≤w) (w1 : w≤1) : |w*slope w|≤10 := by
  have w4 := pow_le_one 4 hw w1
  have w6 := pow_le_one 6 hw w1
  have p4 := pow_nonneg hw 4
  have p6 := pow_nonneg hw 6
  rw [abs_le]
  unfold slope
  constructor <;> nlinarith only [w4,w6,p4,p6]

theorem absolute_drift (w : ℝ) (n : Nat) (hw : 0<w) (w1 : w≤1) :
    |drift w n|≤28*((n:ℝ)+1)*(4/27:ℝ)^n := by
  obtain ⟨se,up,_⟩ := bounds w n hw w1
  have β := b_bounds w hw.le w1
  have m := mean_bounds w (n+1) hw.le
  push_cast at m
  have q1 := q_one_le w (n+1) hw.le
  have sq1 : 1≤q w (n+1)^2 := by nlinarith only [q1,sq_nonneg (q w (n+1)-1)]
  have pp : 0≤(4/27:ℝ)^n := by positivity
  have pn : 0≤(n:ℝ)+1 := by positivity
  have pβ := pow_nonneg β.1 n
  have w6 := pow_nonneg hw.le 6
  have a : |6*extra w n|≤6*(4/27:ℝ)^n := by rw [abs_of_nonneg (by positivity)]; linarith only [up]
  have bterm : |((n:ℝ)+1)*w^6*(b w)^n*(w*slope w)/q w (n+1)^2|≤
      ((n:ℝ)+1)*(4/27:ℝ)^n*10 := by
    rw [abs_div,abs_of_nonneg (sq_nonneg (q w (n+1))),abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg pn w6) pβ)]
    refine (div_le_self (mul_nonneg (mul_nonneg (mul_nonneg pn w6) pβ) (abs_nonneg _)) sq1).trans ?_
    apply mul_le_mul _ (slope_bound w hw.le w1) (abs_nonneg _) (mul_nonneg pn pp)
    exact mul_le_mul (mul_le_of_le_one_right pn (pow_le_one 6 hw.le w1)) (pow_le_pow_left β.1 β.2 n) pβ pn
  have cterm : |2*extra w n*mean w (n+1)|≤2*(4/27:ℝ)^n*(6*((n:ℝ)+1)) := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) m.1)]
    exact mul_le_mul (by linarith only [up]) m.2 m.1 (by positivity)
  have ab := abs_add (6*extra w n) (((n:ℝ)+1)*w^6*(b w)^n*(w*slope w)/q w (n+1)^2)
  have abc := abs_sub (6*extra w n+((n:ℝ)+1)*w^6*(b w)^n*(w*slope w)/q w (n+1)^2)
    (2*extra w n*mean w (n+1))
  calc
    |drift w n| ≤ _ := abc
    _ ≤ _ := add_le_add (ab.trans (add_le_add a bterm)) cterm
    _ ≤ 28*((n:ℝ)+1)*(4/27:ℝ)^n := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) pp]

theorem uniform (w : ℝ) (n : Nat) (hw : 0<w) (w1 : w≤1) :
    |(3:ℝ)^(n+1)*shiftGain w n|≤168*((n:ℝ)+1)*(4/9:ℝ)^n := by
  have drift_bound := absolute_drift w n hw w1
  have f1 := (bounds w n hw w1).2.2
  have gain_bound : |shiftGain w n|≤2*(28*((n:ℝ)+1)*(4/27:ℝ)^n) := by
    rw [gain_eq w n hw,abs_div,abs_of_nonneg (by linarith only [f1] : 0≤f w n),abs_mul]
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_self (by positivity) f1).trans (mul_le_mul_of_nonneg_left drift_bound (by norm_num))
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(3:ℝ)^(n+1))]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left gain_bound (by positivity)
    _ = 168*((n:ℝ)+1)*(4/9:ℝ)^n := by
      rw [pow_succ,show (4/9:ℝ)=3*(4/27) by norm_num,mul_pow]
      ring

theorem absolute (w : ℝ) (hw : 0<w) (w1 : w≤1) :
    Summable (fun n : Nat => |(3:ℝ)^(n+1)*shiftGain w n|) := by
  have geo : Summable (fun n : Nat => (4/9:ℝ)^n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have weighted := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(4/9:ℝ)) (by norm_num [Real.norm_eq_abs])
  simp only [pow_one] at weighted
  have major := (weighted.add geo).mul_left (168:ℝ)
  apply Summable.of_nonneg_of_le (fun n => abs_nonneg _)
    (fun n => (uniform w n hw w1).trans_eq (by change _=168*((n:ℝ)*(4/9)^n+(4/9)^n); ring)) major

#print axioms true_rods
#print axioms absolute

end
end WalkEnergy131
