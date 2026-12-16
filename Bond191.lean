import Kernel189
import Mathlib.Tactic.FieldSimp

/-! Real zero-field correlations on an arbitrary finite common-coupling
graph. The new bond can be inserted into any subset of the other bonds. -/
namespace Bond191
open Kernel189 GraphSources105 Cross189 Double105
open scoped BigOperators
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (E : Finset I) (a b : I → V) (K : ℝ)

theorem den_pos : 0<gibbs E a b K (fun _ => 0) := by
  simp only [gibbs,chi,pow_zero,Finset.prod_const_one,one_mul]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem insert_raw (e : I) (he : e ∉ E) (P : V → ℕ) :
    gibbs (insert e E) a b K P =
    Real.cosh K*(gibbs E a b K P + Real.tanh K *
       gibbs E a b K (fun v => P v+ends (a e) (b e) v)) := by
  rw [gibbs,gibbs,gibbs,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_insert he,mul_add,Real.exp_add,physical_bond,chi_mul,one_edge]
  ring

theorem insert_spin (e : I) (he : e ∉ E) (P : V → ℕ) :
    spin (insert e E) a b K P =
      (spin E a b K P + Real.tanh K * spin E a b K (fun v => P v+ends (a e) (b e) v)) /
      (1+Real.tanh K*G E a b K (a e) (b e)) := by
  simp only [G,spin,insert_raw E a b K e he,zero_add]
  have h := (den_pos E a b K).ne'
  have alg (x y z r d : ℝ) (hd : d≠0) :
      (x+r*y)/(d+r*z)=(x/d+r*(y/d))/(1+r*(z/d)) := by
    have e : 1+r*(z/d)=(d+r*z)/d := by rw [add_div,div_self hd,mul_div_assoc]
    rw [e,←mul_div_assoc,←add_div,div_div_div_cancel_right _ hd]
  rw [mul_div_mul_left _ _ (Real.cosh_pos K).ne']
  exact alg _ _ _ _ _ h

theorem cov (hk : 0≤K) (x y u v : V) :
    let g := G E a b K
    let U := spin E a b K (fun i => ends x y i+ends u v i)
    0≤U-g x y*g u v ∧ U-g x y*g u v≤g x u*g y v+g x v*g y u := by
  have h := all_three E a b K hk x y u v
  dsimp only [J,G] at *
  constructor <;> linarith only [h.1,h.2.2.1,h.2.2.2]

theorem algebra (A B C t m : ℝ) (ht : 0≤t) (hc : 0≤C)
    (h : 0≤B-A*C ∧ B-A*C≤m) :
    0≤(A+t*B)/(1+t*C)-A ∧ (A+t*B)/(1+t*C)-A≤t*m := by
  have p : 0<1+t*C := by positivity
  have e : (A+t*B)/(1+t*C)-A=t*(B-A*C)/(1+t*C) := by
    field_simp
    ring
  rw [e]
  have z := mul_nonneg ht h.1
  refine ⟨div_nonneg z p.le,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left h.2 ht)
  exact div_le_self z (by linarith only [mul_nonneg ht hc])

theorem insert_gain (hk : 0≤K) (e : I) (he : e ∉ E) (x y : V) :
    let g := G E a b K
    let diff := G (insert e E) a b K x y-g x y
    0≤diff ∧ diff≤Real.tanh K*(g x (a e)*g y (b e)+g x (b e)*g y (a e)) := by
  dsimp only
  rw [G,insert_spin E a b K e he]
  apply algebra _ _ _ _ _ _ _ (cov E a b K hk x y (a e) (b e))
  · rw [Real.tanh_eq_sinh_div_cosh]
    apply div_nonneg _ (Real.cosh_pos K).le
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  · exact div_nonneg (positive E a b K _ hk) (den_pos E a b K).le

#print axioms den_pos
#print axioms insert_raw
#print axioms insert_spin
#print axioms cov
#print axioms algebra
#print axioms insert_gain
end
end Bond191
