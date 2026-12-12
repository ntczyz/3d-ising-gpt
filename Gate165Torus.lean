import Gate165Cover
open Finset Classical Real
open scoped BigOperators
noncomputable section
namespace Grid165
open Gate165 Axis
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]

def Z (e : Motion I J H) (K : ℝ) :=
  ∑ f : State (Site I J H), allBonds e K f x * allBonds e K f y * allBonds e K f z

theorem arbitrary {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]
    (L : Layout B V) (K : ℝ) :
    (∑ f : State V,∏ b,energyWeight K (f ∘ L b) cubeEdges) =
    (cosh K)^(12*Fintype.card B)*2^Fintype.card V*
      contract L (fun _ => fromPairs (tanh K)) := by
  rw [mul_assoc,←network,pow_mul,mul_sum]
  apply sum_congr rfl
  intro f _
  simp only [cube_physical,prod_mul_distrib,prod_const,card_univ]

theorem partition (e : Motion I J H) (K : ℝ) (m : Block I J H → Axis) :
    Z e K = (cosh K)^(12*Fintype.card (Block I J H))*2^Fintype.card (Site I J H)*
      contract (layout e m) (fun _ => fromPairs (tanh K)) := by
  rw [Z,←arbitrary]
  exact sum_congr rfl (fun f _ => coverage e K f m)

theorem axis_independent (e : Motion I J H) (K : ℝ) (m r : Block I J H → Axis) :
    contract (layout e m) (fun _ => fromPairs (tanh K)) =
      contract (layout e r) (fun _ => fromPairs (tanh K)) := by
  have v : 0 < cosh K := by
    rw [cosh_eq]
    exact div_pos (add_pos (exp_pos _) (exp_pos _)) (by norm_num)
  have h := (partition e K m).symm.trans (partition e K r)
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ v.ne') (pow_ne_zero _ (by norm_num))) h

def crossed (b : Block I J H) := if b.1 then y else x

theorem real_grid (e : Motion I J H) (K : ℝ) :
    Z e K = (cosh K)^(3*Fintype.card (Site I J H))*2^Fintype.card (Site I J H)*
      contract (layout e crossed) (fun _ => fromPairs (tanh K)) := by
  have v : 12*Fintype.card (Block I J H)=3*Fintype.card (Site I J H) := by
    simp only [Block,Site,Corner,Fintype.card_prod,Fintype.card_bool]
    ring
  rw [partition e K crossed,v]

#print axioms partition
#print axioms axis_independent
#print axioms real_grid
end Grid165
