import WalshSets105
namespace WalshGibbs105
open BigOperators Finset StarDelete105 StarCancel105 GraphSources105 ResumStar105 WalshSets105
noncomputable section
variable {V I : Type*} [DecidableEq V] [DecidableEq I]
theorem flipBond (a b : I → V) (v : V) (E : Finset I) (loops : ∀ i∈E,a i≠b i)
    (σ : V → Bool) (i : I) (hi : i∈star a b v E) :
    bond a b (StarDelete105.flip v σ) i= -bond a b σ i := by
  have hh := mem_sdiff.mp hi
  have ab := loops i hh.1
  by_cases ha : a i=v <;> by_cases hb : b i=v
  · exact (ab (ha.trans hb.symm)).elim
  · cases hσ : σ v <;> simp [StarDelete105.flip,bond,ha,hb,hσ,Incident102.sign] <;> split_ifs <;> simp
  · cases hσ : σ v <;> simp [StarDelete105.flip,bond,ha,hb,hσ,Incident102.sign]
  · exact (hh.2 (mem_filter.mpr ⟨hh.1,ha,hb⟩)).elim
theorem balance (a b : I → V) (v : V) (E : Finset I) (loops : ∀ i∈E,a i≠b i)
    (six : (star a b v E).card=6) (u : ℝ) (σ : V → Bool) :
    let S := star a b v E
    let J := fun ψ => N u S (bond a b ψ)
    weights a b E u σ*(den u-J σ)=weights a b E u (StarDelete105.flip v σ)*(den u-J (StarDelete105.flip v σ)) := by
  let S := star a b v E
  let D := delete a b v E
  have p (ψ : V → Bool) : weights a b E u ψ=weights a b S u ψ*weights a b D u ψ :=
    (Finset.prod_sdiff (Finset.filter_subset _ _) : _).symm
  have flip := flipBond a b v E loops σ
  have nm := negN u flip
  have row := localId u S (bond a b σ) six (fun i _ => by cases σ (a i) <;> cases σ (b i) <;> norm_num [bond,Incident102.sign] <;> split_ifs <;> norm_num)
  have fm : weights a b S u (StarDelete105.flip v σ)=∏ i∈S,(1+(-u)*bond a b σ i) := by
    apply Finset.prod_congr rfl; intro i hi
    change 1+u*bond a b (StarDelete105.flip v σ) i=_
    rw [flip i hi]; ring
  change weights a b E u σ*(den u-N u S (bond a b σ))=weights a b E u (StarDelete105.flip v σ)*(den u-N u S (bond a b (StarDelete105.flip v σ)))
  change N u S (bond a b (StarDelete105.flip v σ))= -N u S (bond a b σ) at nm
  rw [p σ,p (StarDelete105.flip v σ),invariant, fm,nm]
  change _=((∏ i∈S,(1+(-u)*bond a b σ i))*weights a b D u σ)*(den u- -N u S (bond a b σ))
  change ((∏ i∈S,(1+u*bond a b σ i))+(∏ i∈S,(1+(-u)*bond a b σ i)))*N u S (bond a b σ)=_ at row
  change ((∏ i∈S,(1+u*bond a b σ i))*_)*_=_
  linear_combination -(weights a b D u σ)*row

theorem rawUpdate [Fintype V] (a b : I → V) (v : V) (E : Finset I) (loops : ∀ i∈E,a i≠b i)
    (six : (star a b v E).card=6) (u : ℝ) (τ : V → ℕ) (odd : Odd (τ v)) :
    let M := fun k => ∑ H∈(star a b v E).powersetCard k,raw E a b u (fun x => τ x+deg a b H x)
    den u*raw E a b u τ=a1 u*M 1+a3 u*M 3+a5 u*M 5 := by
  let S := star a b v E
  let X := fun σ : V → Bool => chi τ σ*weights a b E u σ
  let J := fun σ : V → Bool => N u S (bond a b σ)
  let Y := fun σ : V → Bool => X σ*(den u-J σ)
  have flip (σ : V → Bool) : Y (StarDelete105.flip v σ)= -Y σ := by
    dsimp [Y,X,J]; rw [flip_chi v τ odd]
    have bal := balance a b v E loops six u σ
    change weights a b E u σ*(den u-J σ)=weights a b E u _*(den u-J _) at bal
    change -chi τ σ * _*(den u-J _)= -(chi τ σ* _*(den u-J σ))
    rw [mul_assoc,mul_assoc,←bal]; ring
  have hz := (StarDelete105.flip v).sum_comp Y
  simp only [flip,Finset.sum_neg_distrib] at hz
  have z : ∑ σ,Y σ=0 := by linarith
  have full (p : V → ℕ) : (∑ σ : V → Bool,chi p σ*weights a b E u σ)=raw E a b u p := by simp [weights,raw,add_comm]
  have group (k : ℕ) : (∑ σ : V → Bool,X σ*WalshSets105.E S (bond a b σ) k)=
      ∑ H∈S.powersetCard k,raw E a b u (fun x => τ x+deg a b H x) := by
    simp only [WalshSets105.E,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro H _
    rw [←full]
    apply Finset.sum_congr rfl; intro σ _
    rw [show H.prod (bond a b σ)=chi (deg a b H) σ from edges a b H σ]
    simp only [X,chi,pow_add,Finset.prod_mul_distrib]; ring
  have xy : (∑ σ : V → Bool,X σ*J σ) = a1 u*(∑ σ,X σ*WalshSets105.E S (bond a b σ) 1)+
      a3 u*(∑ σ,X σ*WalshSets105.E S (bond a b σ) 3)+a5 u*(∑ σ,X σ*WalshSets105.E S (bond a b σ) 5) := by
    simp only [J,N,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [mul_left_comm (X _) (a1 u),mul_left_comm (X _) (a3 u),mul_left_comm (X _) (a5 u)]
  simp only [Y,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,xy,group] at z
  rw [show (∑ σ,X σ)=raw E a b u τ from full τ] at z
  dsimp only
  linear_combination z
theorem normalized [Fintype V] (a b : I → V) (v : V) (E : Finset I) (loops : ∀ i∈E,a i≠b i)
    (six : (star a b v E).card=6) (K : ℝ) (τ : V → ℕ) (odd : Odd (τ v)) :
    let u := K.tanh
    let M := fun k => ∑ H∈(star a b v E).powersetCard k,GibbsMono105.corr E a b K (fun x => τ x+deg a b H x)
    den u*GibbsMono105.corr E a b K τ=a1 u*M 1+a3 u*M 3+a5 u*M 5 := by
  let u := K.tanh
  let Z := raw E a b u (fun _ => 0)
  have ratio (p : V → ℕ) : raw E a b u p/Z=GibbsMono105.corr E a b K p := by
    dsimp only [Z,GibbsMono105.corr]
    rw [expansion,expansion,exact_correlation,mul_div_mul_left]; positivity
  have h := congrArg (fun z : ℝ => z/Z) (rawUpdate a b v E loops six u τ odd)
  simp only [add_div,mul_div_assoc,Finset.sum_div,ratio] at h
  exact h
end
end WalshGibbs105
#print axioms WalshGibbs105.rawUpdate
