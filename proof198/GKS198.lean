import Ferro198

namespace Ferro198
open GraphSources105 Double105 Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def cross (w : Weight V) (p q : V → ℕ) (σ τ : V → Bool) :=
  (chi p σ-chi p τ)*(chi q σ-chi q τ)*(w σ*w τ)

theorem identity {w : Weight V} (p q : V → ℕ) (η : V → Bool) :
    ∑ σ, cross w p q σ (twist σ η) =
    ((1-chi p η)*(1-chi q η))*mom (fun σ => w σ*w (twist σ η)) (p+q) := by
  rw [mom,mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [cross,chi_twist,chi_twist,chi_add]
  ring

theorem duplicate_sum (w : Weight V) (p q : V → ℕ) :
    ∑ η,∑ σ,cross w p q σ (twist σ η) =
    2*(mom w (p+q)*Z w-mom w p*mom w q) := by
  have tr : ∑ η,∑ σ,cross w p q σ (twist σ η) = ∑ σ,∑ τ,cross w p q σ τ := by
    rw [Finset.sum_comm]
    exact sum_congr rfl (fun σ _ => Equiv.sum_comp (twist σ) _)
  rw [tr]
  let f (r : V → ℕ) (σ : V → Bool) := chi r σ*w σ
  have split (σ τ : V → Bool) :
      cross w p q σ τ = f (p+q) σ*w τ - f p σ*f q τ - f q σ*f p τ + w σ*f (p+q) τ := by
    simp only [f,cross,chi_add]; ring
  have fact (a b : Weight V) : (∑ σ,∑ τ,a σ*b τ)=(∑ σ,a σ)*(∑ τ,b τ) := by
    simp only [←mul_sum,←sum_mul]
  simp only [split,sum_add_distrib,sum_sub_distrib,fact,mass,mom,f]
  ring

theorem gks {w : Weight V} (hw : Ferro w) (p q : V → ℕ) : 0≤cov w p q := by
  have h : 0 ≤ ∑ η,∑ σ,cross w p q σ (twist σ η) := by
    apply sum_nonneg
    intro η _
    rw [identity]
    exact mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (bound p η).2) (sub_nonneg.mpr (bound q η).2))
      (positive (mask hw η) _)
  rw [duplicate_sum] at h
  unfold cov mean
  rw [sub_nonneg,div_mul_div_comm,div_le_div_iff (mul_pos (zpos hw) (zpos hw)) (zpos hw)]
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (zpos hw).le

#print axioms identity
#print axioms duplicate_sum
#print axioms gks
end
end Ferro198
