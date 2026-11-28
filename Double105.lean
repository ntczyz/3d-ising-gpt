import GraphSources105
namespace Double105
open GraphSources105
open Incident102 (sign)
open BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def twist (σ : V → Bool) : (V → Bool) ≃ (V → Bool) where
  toFun η v := if σ v then η v else !(η v)
  invFun η v := if σ v then η v else !(η v)
  left_inv η := by funext v; cases h : σ v <;> simp [h]
  right_inv η := by funext v; cases h : σ v <;> simp [h]

theorem sign_twist (σ η : V → Bool) (v : V) :
    sign (twist σ η v)=sign (σ v)*sign (η v) := by
  cases h : σ v <;> cases t : η v <;> simp [twist,sign,h,t]

theorem chi_twist (τ : V → ℕ) (σ η : V → Bool) : chi τ (twist σ η)=chi τ σ*chi τ η := by
  simp only [chi,sign_twist,mul_pow,Finset.prod_mul_distrib]

theorem chi_mul (p q : V → ℕ) (σ : V → Bool) : chi (fun v => p v+q v) σ=chi p σ*chi q σ := by
  simp only [chi,pow_add,Finset.prod_mul_distrib]

theorem chi_abs (τ : V → ℕ) (σ : V → Bool) : |chi τ σ|=1 := by
  have s (v : V) : |sign (σ v)|=1 := by cases h : σ v <;> norm_num [sign,h]
  simp [chi,Finset.abs_prod,abs_pow,s]

def W (E : Finset I) (a b : I → V) (K : ℝ) (σ : V → Bool) :=
  Real.exp (K*∑ e∈E,sign (σ (a e))*sign (σ (b e)))
def active (E : Finset I) (a b : I → V) (η : V → Bool) := E.filter (fun e => η (a e)=η (b e))

theorem duplicate (E : Finset I) (a b : I → V) (K : ℝ) (σ η : V → Bool) :
    W E a b K σ * W E a b K (twist σ η) = W (active E a b η) a b (2*K) σ := by
  rw [W,W,W,←Real.exp_add]
  congr 1
  simp only [active,Finset.sum_filter,sign_twist]
  rw [←mul_add,←Finset.sum_add_distrib,mul_comm 2 K,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  cases h : η (a e) <;> cases t : η (b e) <;> cases ha : σ (a e) <;> cases hb : σ (b e) <;> norm_num [sign,h,t,ha,hb]

theorem positive (E : Finset I) (a b : I → V) (K : ℝ) (p : V → ℕ) (hk : 0≤K) :
    0≤gibbs E a b K p := by
  rw [gibbs_source]
  have hu : 0≤Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq]
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)) (Real.cosh_pos _).le
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro h _
  split_ifs <;> positivity

theorem mask_nonnegative (E : Finset I) (a b : I → V) (K : ℝ) (hk : 0≤K)
    (p q : V → ℕ) (η : V → Bool) :
    0 ≤ ∑ σ : V → Bool,(chi p σ-chi p (twist σ η))*(chi q σ-chi q (twist σ η))*
      (W E a b K σ*W E a b K (twist σ η)) := by
  have h (σ : V → Bool) : (chi p σ-chi p (twist σ η))*(chi q σ-chi q (twist σ η))*
      (W E a b K σ*W E a b K (twist σ η)) =
      ((1-chi p η)*(1-chi q η))*(chi (fun v => p v+q v) σ*W (active E a b η) a b (2*K) σ) := by
    rw [duplicate,chi_twist,chi_twist,chi_mul]; ring
  simp only [h,←Finset.mul_sum]
  apply mul_nonneg _ (positive _ _ _ _ _ (by linarith))
  have hc (r : V → ℕ) : chi r η≤1 := (le_abs_self _).trans_eq (chi_abs r η)
  exact mul_nonneg (sub_nonneg.mpr (hc _)) (sub_nonneg.mpr (hc _))

theorem covariance (E : Finset I) (a b : I → V) (K : ℝ) (hk : 0≤K) (p q : V → ℕ) :
    gibbs E a b K p * gibbs E a b K q ≤ gibbs E a b K (fun v => p v+q v) * gibbs E a b K (fun _ => 0) := by
  let w := W E a b K
  let t := fun (σ τ : V → Bool) => (chi p σ-chi p τ)*(chi q σ-chi q τ)*(w σ*w τ)
  have non : 0 ≤ ∑ σ,∑ τ,t σ τ := by
    calc
      0 ≤ ∑ η,∑ σ,t σ (twist σ η) := Finset.sum_nonneg (fun η _ => mask_nonnegative _ _ _ _ hk _ _ η)
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun σ _ => Equiv.sum_comp (twist σ) _)
  let f := fun σ => chi p σ*w σ
  let g := fun σ => chi q σ*w σ
  let h := fun σ => chi p σ*chi q σ*w σ
  have split (σ τ : V → Bool) : t σ τ=h σ*w τ - f σ*g τ - g σ*f τ + w σ*h τ := by
    dsimp [t,f,g,h]; ring
  have fact (a b : (V → Bool) → ℝ) :
      (∑ σ,∑ τ,a σ*b τ)=(∑ σ,a σ)*(∑ τ,b τ) := by simp only [←Finset.mul_sum,←Finset.sum_mul]
  simp only [split,Finset.sum_add_distrib,Finset.sum_sub_distrib,fact] at non
  have hh : (∑ σ,h σ) = gibbs E a b K (fun v => p v+q v) := by simp only [gibbs,chi_mul,h,w,W]
  have ww : (∑ σ,w σ) = gibbs E a b K (fun _ => 0) := by simp [gibbs,w,W,chi]
  rw [hh,ww] at non
  change (∑ σ,f σ)*(∑ σ,g σ) ≤ _
  linarith only [non]

end
end Double105


