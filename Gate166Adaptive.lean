import Gate165Shared
open Finset Classical Real
open scoped BigOperators
noncomputable section
namespace Grid166
open Gate165 Grid165 Axis

def view (i : Axis) : State Corner ≃ State Port :=
  (Equiv.ofBijective _ (bij i)).symm.arrowCongr (Equiv.refl Bool)

theorem view_eq (i : Axis) (x : State Corner) : view i x = x ∘ oriented i := rfl

theorem char_rotate (i : Axis) (z x : State Corner) :
    chi (z ∘ oriented i) (x ∘ oriented i)=chi z x := by
  simp only [chi,sign,occupied,prod_filter]
  exact Equiv.prod_comp (Equiv.ofBijective _ (bij i))
    (fun c => if x c=true then spin (z c) else 1)

theorem response_rotated (i : Axis) (K : ℝ) (z : State Corner) :
    ∑ x,chi z x * energyWeight K (view i x) cubeEdges =
      (cosh K)^12 * (2^Fintype.card Port * fromPairs (tanh K) (view i z)) := by
  have h := response K (view i z)
  rw [←Equiv.sum_comp (view i)] at h
  simpa only [view_eq,char_rotate] using h

theorem local_axis (i j : Axis) (K : ℝ) (z : State Corner) :
    fromPairs (tanh K) (z ∘ oriented i) = fromPairs (tanh K) (z ∘ oriented j) := by
  have c : 0 < cosh K := by rw [cosh_eq]; exact div_pos (add_pos (exp_pos _) (exp_pos _)) (by norm_num)
  have h := response_rotated i K z
  have g := response_rotated j K z
  simp only [view_eq,local_cover] at h g
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num))
    (mul_left_cancel₀ (pow_ne_zero _ c.ne') (h.symm.trans g))

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]

theorem adaptive (e : Motion I J H) (K : ℝ)
    (m : State (Site I J H) → Block I J H → Axis) :
    Z e K=(cosh K)^(3*Fintype.card (Site I J H))*2^Fintype.card (Site I J H)*
      ∑ z : State (Site I J H),∏ b,fromPairs (tanh K) (z ∘ layout e (m z) b) := by
  rw [shared e K crossed]
  congr 1
  exact sum_congr rfl (fun z _ => prod_congr rfl (fun b _ =>
    local_axis (crossed b) (m z b) K (z ∘ location e b)))

#print axioms local_axis
#print axioms adaptive
end Grid166
