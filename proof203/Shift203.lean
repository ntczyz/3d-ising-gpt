import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Shift203
open Real
noncomputable section
def x (K : ℝ) := exp (-4*K)
def rho (K M : ℝ) := (1-x K)/(4*M^2)
def shift (K M : ℝ) := log (1+rho K M)/4
def prob (C M : ℝ) := 1/(120*C*M^2)

theorem rho_range (K M : ℝ) (hk : 0≤K) (hm : 1≤M) :
    0≤rho K M ∧ rho K M≤1/(4*M^2) ∧ 1/(4*M^2)≤1/4 := by
  have hx : x K≤1 := exp_le_one_iff.mpr (by linarith)
  have hp : 0<x K := exp_pos _
  have t : 0<4*M^2 := by positivity
  refine ⟨div_nonneg (sub_nonneg.mpr hx) t.le,
    div_le_div_of_nonneg_right (sub_le_self _ hp.le) t.le,?_⟩
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith : (4:ℝ)≤4*M^2)

theorem tune (K M : ℝ) (hk : 0≤K) (hm : 1≤M) :
    x (K-shift K M)=x K*(1+rho K M) := by
  have v := (rho_range K M hk hm).1
  rw [x,shift,show -4*(K-log (1+rho K M)/4)= -4*K+log (1+rho K M) by ring,
      exp_add,exp_log (by linarith)]
  rfl

theorem step_shift (K M : ℝ) (hk : 0≤K) (hm : 1≤M) :
    0≤shift K M ∧ shift K M≤K ∧ shift K M≤1/(16*M^2) ∧
    sqrt (shift K M)≤1/(4*M) := by
  obtain ⟨hp,hu,_hq⟩ := rho_range K M hk hm
  have h : shift K M≤1/(16*M^2) := by
    have a := log_le_sub_one_of_pos (show 0<1+rho K M by linarith)
    rw [shift,show 1/(16*M^2)=(1/(4*M^2))/4 by ring]
    linarith
  refine ⟨div_nonneg (log_nonneg (by linarith)) (by norm_num),?_,h,?_⟩
  · have v : x (K-shift K M)≤1 := by
      rw [tune K M hk hm]
      have p : x K≤1 := exp_le_one_iff.mpr (by linarith)
      have g : rho K M≤1-x K := by
        unfold rho
        rw [div_le_iff (by positivity)]
        exact le_mul_of_one_le_right (sub_nonneg.mpr p) (by nlinarith)
      linarith only [g,mul_le_mul_of_nonneg_right p hp]
    rw [x,exp_le_one_iff] at v
    linarith
  · rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by rw [show (1/(4*M))^2=1/(16*M^2) by ring];exact h⟩

theorem step_big (K M : ℝ) (hk : 1/8≤K) (hm : 1≤M) :
    1/(60*M^2)≤shift K M ∧ 1/16≤K-shift K M := by
  have hn : 0≤K := by linarith
  obtain ⟨hp,hu,hq⟩ := rho_range K M hn hm
  have h : 3/2≤exp (4*K) := by linarith [add_one_le_exp (4*K)]
  have hx : x K ≤ 2/3 := by
    rw [x,neg_mul,exp_neg,inv_eq_one_div,div_le_iff (exp_pos _)]
    linarith
  have pr : 1/(12*M^2)≤rho K M := by
    rw [rho,show 1/(12*M^2)= (1/3)/(4*M^2) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h1 : 0<1+rho K M := by linarith
  have lo := log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [log_inv] at lo
  have bound : (1+rho K M)⁻¹≤1-4/5*rho K M := by
    rw [inv_eq_one_div,div_le_iff h1]
    nlinarith
  constructor
  · rw [shift,show 1/(60*M^2)= (1/(12*M^2))/5 by ring]
    linarith
  · have g := (step_shift K M hn hm).2.2.1
    rw [show 1/(16*M^2)= (1/(4*M^2))/4 by ring] at g
    linarith

theorem tuning (K C M : ℝ) (hk : 1/8≤K) (hc : 1≤C) (hm : 1≤M) :
    0<prob C M ∧ prob C M ≤ 1/2 ∧
    2*C≤shift K M/prob C M ∧ 1/16≤K-shift K M/prob C M*prob C M := by
  have p : 0<prob C M := by unfold prob;positivity
  obtain ⟨lb,lt⟩ := step_big K M hk hm
  refine ⟨p,?_,?_,by rwa [div_mul_cancel₀ _ p.ne']⟩
  · unfold prob
    exact one_div_le_one_div_of_le (by norm_num)
      (by nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg M)] : (2:ℝ)≤120*C*M^2)
  · rw [le_div_iff p]
    apply le_trans _ lb
    unfold prob
    apply le_of_eq
    field_simp
    ring

#print axioms tune
#print axioms step_shift
#print axioms step_big
#print axioms tuning
end
end Shift203
