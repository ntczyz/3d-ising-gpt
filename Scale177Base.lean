import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Here x=exp(-2K), u=2 sinh(2K) exp(-2p).
rho is the first normalized aligned-bond covariance. -/
namespace Scale177
noncomputable section

def U (x : ℝ) := x^2*(1-x^2)
def L (x : ℝ) := U x/(1+x^3)^2
def temp (x : ℝ) := (1-x)/(1+x)
def lower (x : ℝ) := x^6*(1-x^2)^2/16
def tail (x : ℝ) := 2*x^10+3^11*x^12/(1-3*x)+(3^5*x^6/(1-3*x))^2

theorem peak (x : ℝ) : U x ≤ 1/4 := by
  unfold U
  nlinarith [sq_nonneg (x^2-1/2)]

theorem rho_low {x u : ℝ} (p : 0<x) (q : 0<u) (z : u ≤ U x) :
    64*u^8 ≤ lower x := by
  have u5 : (U x)^5 ≤ (1/4:ℝ)^5 := pow_le_pow_left (q.le.trans z) (peak x) _
  have a : (U x)^5*(1-x^2) ≤ (1/4:ℝ)^5 :=
    (mul_le_of_le_one_right (pow_nonneg (q.le.trans z) _) (sub_le_self _ (sq_nonneg x))).trans u5
  have b := mul_le_mul_of_nonneg_right a (show 0 ≤ 64*x^6*(1-x^2)^2 by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left q.le z 8) (by norm_num : (0:ℝ) ≤ 64)).trans ?_
  unfold U lower at *
  linarith only [b]

theorem hot {x u : ℝ} (a : 1/2 ≤ x) (b : x<1) (h : L x ≤ u) :
    144*(temp x)^2 ≤ 2304*u^2 := by
  have px : 0<x := by linarith
  have w : 0≤temp x := div_nonneg (sub_nonneg.mpr b.le) (by positivity)
  have g : (1+x^3)^2 ≤ (1+x)^2 := by
    have c : x^3 ≤ x := by
      simpa using pow_le_pow_of_le_one px.le b.le (by norm_num : 1 ≤ (3:ℕ))
    exact pow_le_pow_left (by positivity) (by linarith) _
  have e : temp x ≤ 4*u := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤4))
    unfold L U temp
    rw [←mul_div_assoc,div_le_div_iff (by positivity) (by positivity)]
    calc
      _ ≤ (1-x)*(1+x)^2 := mul_le_mul_of_nonneg_left g (by linarith)
      _ ≤ 4*x^2*((1-x)*(1+x)^2) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) (sq_nonneg _)) (by nlinarith)
      _ = _ := by ring
  nlinarith only [pow_le_pow_left w e 2]

theorem cold {x u : ℝ} (p : 0<x) (a : x≤1/2) (h : L x ≤ u) : x^2 ≤ 2*u := by
  have c := pow_le_pow_left p.le a 3
  have d := pow_le_pow_left p.le a 2
  have e : (1+x^3)^2 ≤ 2*(1-x^2) := by
    have k := pow_le_pow_left (by positivity : 0 ≤ 1+x^3)
      (add_le_add (le_refl (1:ℝ)) c) 2
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2))
  rw [L,U,←mul_div_assoc,le_div_iff (by positivity)]
  exact (mul_le_mul_of_nonneg_left e (sq_nonneg x)).trans_eq (by ring)

#print axioms rho_low
#print axioms hot
#print axioms cold
end
end Scale177
