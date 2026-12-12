import Hyper167
open Gate165 Grid165 Grid166 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Hyper167
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]

def thermal (L : Layout B V) (K : ℝ) (z : State V) (b : B) (r : Tag) : ℝ :=
  raw K (z ∘ L b) r

theorem scale_kept (L : Layout B V) (K : ℝ) (z : State V) :
    (16*cosh K^12)^Fintype.card B * kept L mask (cost L (tanh K) z) z =
      kept L mask (thermal L K z) z := by
  rw [kept,kept,mul_sum]
  refine sum_congr rfl (fun r _ => ?_)
  split
  · rw [←mul_assoc,←card_univ,←prod_const,←prod_mul_distrib]
    simp only [cost,from_amplitude,thermal]
  · exact mul_zero _

def closed (L : Layout B V) (K : ℝ) : ℝ :=
  (∑ s ∈ labels L,kept L mask (thermal L K (leader L s)) (leader L s)) *
    ((kernel (record L)).card : ℝ)

theorem scale_reduced (L : Layout B V) (K : ℝ) :
    (16*cosh K^12)^Fintype.card B * reduced L (tanh K) = closed L K := by
  rw [reduced,closed,←mul_assoc,mul_sum]
  simp only [scale_kept]

theorem scaled_partition (L : Layout B V) (K : ℝ) :
    (∑ x : State V,∏ b,((16*cosh K^12)*cube (tanh K) (x ∘ L b))) = closed L K := by
  rw [←scale_reduced,←collect,mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [prod_mul_distrib,prod_const,card_univ]

theorem summed (L : Layout B V) (K : ℝ) :
    (∑ x : State V,∏ b,harmonics mask (thermal L K x) b (x ∘ L b)) = closed L K := by
  rw [←scaled_partition]
  exact sum_congr rfl (fun x _ => prod_congr rfl (fun b _ => (local_sum K (x ∘ L b)).symm))

theorem constant (K : ℝ) {N g : ℕ} (w : N = 4*g) :
    cosh K^(3*N) * (2:ℝ)^N = (16*cosh K^12)^g := by
  rw [w,←Nat.mul_assoc,show (3:ℕ)*4=12 from rfl,pow_mul,pow_mul,mul_pow,
      show (2:ℝ)^4=16 by norm_num,mul_comm]

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]

theorem site_count :
    Fintype.card (Site I J H) = 4*Fintype.card (Block I J H) := by
  simp only [Site,Block,Corner,Fintype.card_prod,Fintype.card_bool]
  ring

theorem original (e : Motion I J H) (K : ℝ) (m : Block I J H → Axis) :
    Z e K = closed (layout e m) K := by
  rw [Grid166.original e K m,constant K site_count,scale_reduced]

#print axioms scale_kept
#print axioms scale_reduced
#print axioms summed
#print axioms original
end Hyper167
