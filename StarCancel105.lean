import DelayThermal105
import StarDelete105
namespace StarCancel105
open BigOperators Finset StarDelete105 GraphSources105
noncomputable section
variable {V I : Type*} [DecidableEq V] [DecidableEq I]
def bond (a b : I → V) (σ : V → Bool) (e : I) := Incident102.sign (σ (a e))*Incident102.sign (σ (b e))
theorem bond_sq (a b : I → V) (σ : V → Bool) (e : I) : bond a b σ e^2=1 := by
  unfold bond; cases σ (a e) <;> cases σ (b e) <;> norm_num [Incident102.sign]
theorem cancel (a b : I → V) (E : Finset I) (v : V) (u : ℝ) (σ : V → Bool) :
    weights a b E u σ*LocalKernel105.weight (star a b v E) (fun e => -u*bond a b σ e)=
    (1-u^2)^(star a b v E).card*weights a b (delete a b v E) u σ := by
  let S := star a b v E
  let D := delete a b v E
  have divided : weights a b E u σ=weights a b S u σ*weights a b D u σ :=
    (Finset.prod_sdiff (Finset.filter_subset _ _) : _).symm
  rw [divided,mul_right_comm]
  apply congrArg₂ (·*·) _ rfl
  change (∏ e∈S,(1+u*bond a b σ e))*(∏ e∈S,(1+-u*bond a b σ e))=_
  rw [←Finset.prod_mul_distrib]
  have h (e : I) : (1+u*bond a b σ e)*(1+-u*bond a b σ e)=1-u^2 := by
    linear_combination -u^2*bond_sq a b σ e
  simp only [h,Finset.prod_const,S]

theorem invariant (a b : I → V) (E : Finset I) (v : V) (u : ℝ) (σ : V → Bool) :
    weights a b (delete a b v E) u (StarDelete105.flip v σ)=weights a b (delete a b v E) u σ := by
  apply Finset.prod_congr rfl
  intro e he
  obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp he
  simp [StarDelete105.flip,ha,hb]
theorem flip_chi [Fintype V] (v : V) (τ : V → ℕ) (odd : Odd (τ v)) (σ : V → Bool) :
    chi τ (StarDelete105.flip v σ)= -chi τ σ := by
  have part (x : V) : Incident102.sign (StarDelete105.flip v σ x)^τ x=
      (if x=v then -1 else 1)*Incident102.sign (σ x)^τ x := by
    by_cases h : x=v
    · subst x; cases hh : σ v <;> simp [StarDelete105.flip,Incident102.sign,hh,odd.neg_one_pow]
    · simp [StarDelete105.flip,h]
  simp only [chi,part,Finset.prod_mul_distrib]
  simp

theorem annihilate [Fintype V] (a b : I → V) (E : Finset I) (v : V) (u : ℝ) (τ : V → ℕ)
    (odd : Odd (τ v)) : ∑ σ : V → Bool, chi τ σ * weights a b E u σ *
    LocalKernel105.weight (star a b v E) (fun e => -u*bond a b σ e)=0 := by
  let f (σ : V → Bool) := chi τ σ*((1-u^2)^(star a b v E).card*weights a b (delete a b v E) u σ)
  have g (σ : V → Bool) : f (StarDelete105.flip v σ)= -f σ := by
    dsimp [f]; rw [flip_chi v τ odd,invariant]; ring
  simp only [mul_assoc,cancel]
  change ∑ σ : V → Bool,f σ=0
  have h := (StarDelete105.flip v).sum_comp f
  simp only [g,Finset.sum_neg_distrib] at h
  linarith

theorem update [Fintype V] (a b : I → V) (E : Finset I) (v : V) (u : ℝ) (τ : V → ℕ)
    (odd : Odd (τ v)) :
    raw E a b u τ = -∑ H∈(star a b v E).powerset.erase ∅,(-u)^H.card*raw E a b u (fun x => τ x+deg a b H x) := by
  let S := star a b v E
  have result := annihilate a b E v u τ odd
  have term (H : Finset I) (σ : V → Bool) : chi τ σ*weights a b E u σ*
      LocalKernel105.mono (fun e => -u*bond a b σ e) H=
      (-u)^H.card*(chi (fun x => τ x+deg a b H x) σ*weights a b E u σ) := by
    rw [LocalKernel105.mono,Finset.prod_mul_distrib,Finset.prod_const]
    change _ * (_ * (H.prod (fun e => Incident102.sign (σ (a e))*Incident102.sign (σ (b e)))))= _
    rw [edges]; simp only [chi,pow_add,Finset.prod_mul_distrib]
    ring
  simp only [LocalKernel105.expand,Finset.mul_sum,term] at result
  rw [Finset.sum_comm] at result
  simp only [←Finset.mul_sum] at result
  change (∑ H∈S.powerset,(-u)^H.card*∑ σ : V → Bool,chi (fun x => τ x+deg a b H x) σ*weights a b E u σ)=0 at result
  have sums (p : V → ℕ) : (∑ σ : V → Bool,chi p σ*weights a b E u σ)=raw E a b u p := by
    simp only [weights,raw,add_comm]
  simp only [sums] at result
  rw [←Finset.sum_erase_add _ _ (show ∅∈S.powerset by simp)] at result
  have emptyDeg (x : V) : deg a b ∅ x=0 := by simp [deg]
  simp only [Finset.card_empty,pow_zero,one_mul,emptyDeg,add_zero] at result
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]; exact result
theorem normalized [Fintype V] (a b : I → V) (E : Finset I) (v : V) (K : ℝ) (τ : V → ℕ)
    (odd : Odd (τ v)) : GibbsMono105.corr E a b K τ =
    -∑ H∈(star a b v E).powerset.erase ∅,(-Real.tanh K)^H.card*
       GibbsMono105.corr E a b K (fun x => τ x+deg a b H x) := by
  let u := Real.tanh K
  let Z := raw E a b u (fun _ => 0)
  have ratio (p : V → ℕ) : raw E a b u p/Z=GibbsMono105.corr E a b K p := by
    dsimp only [Z,GibbsMono105.corr]
    rw [expansion,expansion,exact_correlation,mul_div_mul_left]
    positivity
  have h := congrArg (fun z : ℝ => z/Z) (update a b E v u τ odd)
  simp only [neg_div,Finset.sum_div,mul_div_assoc,ratio] at h
  exact h
end
end StarCancel105
#print axioms StarCancel105.update

#print axioms StarCancel105.normalized
