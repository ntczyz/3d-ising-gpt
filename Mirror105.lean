import HankelTail105
import Double105
namespace Mirror105
open GraphSources105 BigOperators
noncomputable section
variable {B U I J : Type*} [Fintype B] [Fintype U] [DecidableEq B] [DecidableEq U] [DecidableEq I] [DecidableEq J]

abbrev V (B U : Type*) := B ⊕ (U ⊕ U)
def left : (B ⊕ U) → V B U := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
def right : (B ⊕ U) → V B U := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)

def split : (V B U → Bool) ≃ ((B → Bool) × (U → Bool) × (U → Bool)) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _))

def energy {X : Type*} (S : Finset I) (a b : I → X) (σ : X → Bool) :=
  ∑ e∈S,Incident102.sign (σ (a e))*Incident102.sign (σ (b e))

def layerEnergy (S : Finset I) (a b : I → B ⊕ U) (P : Finset J) (c d : J → B)
    (σ : V B U → Bool) :=
  energy S a b (σ ∘ left)+energy S a b (σ ∘ right)+energy P c d (σ ∘ Sum.inl)

theorem square (S : Finset I) (a b : I → B ⊕ U) (P : Finset J) (c d : J → B)
    (K : ℝ) (A : ((B ⊕ U) → Bool) → ℝ) :
    (∑ σ : V B U → Bool,A (σ ∘ left)*A (σ ∘ right)*Real.exp (K*layerEnergy S a b P c d σ)) =
    ∑ η : B → Bool,Real.exp (K*energy P c d η)*
      (∑ ξ : U → Bool,A (Sum.elim η ξ)*Real.exp (K*energy S a b (Sum.elim η ξ)))^2 := by
  let term := fun η ξ => A (Sum.elim η ξ)*Real.exp (K*energy S a b (Sum.elim η ξ))
  let density := fun z : (B → Bool) × (U → Bool) × (U → Bool) =>
    Real.exp (K*energy P c d z.1) * (term z.1 z.2.1*term z.1 z.2.2)
  have ll (σ : V B U → Bool) : Sum.elim (split σ).1 (split σ).2.1=σ ∘ left := by
    funext x; cases x <;> rfl
  have rr (σ : V B U → Bool) : Sum.elim (split σ).1 (split σ).2.2=σ ∘ right := by
    funext x; cases x <;> rfl
  have both (σ : V B U → Bool) : A (σ ∘ left)*A (σ ∘ right)*Real.exp (K*layerEnergy S a b P c d σ)=density (split σ) := by
    dsimp only [density,term,layerEnergy]
    rw [ll,rr,mul_add,mul_add,Real.exp_add,Real.exp_add]
    change _=Real.exp (K*energy P c d (σ ∘ Sum.inl)) * _
    ring
  simp_rw [both]
  rw [Equiv.sum_comp (@split B U) density,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro η _
  rw [Fintype.sum_prod_type]
  simp only [density,←Finset.mul_sum,sq,term]
  rw [Finset.sum_mul]

theorem positive (S : Finset I) (a b : I → B ⊕ U) (P : Finset J) (c d : J → B)
    (K : ℝ) (A : ((B ⊕ U) → Bool) → ℝ) :
    0 ≤ ∑ σ : V B U → Bool,A (σ ∘ left)*A (σ ∘ right)*Real.exp (K*layerEnergy S a b P c d σ) := by
  rw [square]
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

end
end Mirror105


