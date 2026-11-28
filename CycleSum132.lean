import CycleLog132
import RingCount132

namespace CycleSum132
open CycleLog132
noncomputable section

def familyTerm (w : ℝ) (N : Nat) := ((RingCount132.rings N).card:ℝ)*logWeight w N
def envelope (j : Nat) : ℝ := 6*((j:ℝ)+3)*(8/9:ℝ)^j

theorem majorant (w : ℝ) (hw : 0≤w) (w1 : w≤1) (j : Nat) :
    0≤familyTerm w (j+2) ∧ familyTerm w (j+2)≤envelope j := by
  obtain ⟨nn,ub⟩ := bound w hw w1 j
  have size : ((RingCount132.rings (j+2)).card:ℝ)≤(6:ℝ)^(j+1) := by exact_mod_cast RingCount132.count (j+2)
  constructor
  · exact mul_nonneg (by positivity) nn
  · calc
      familyTerm w (j+2) ≤ (6:ℝ)^(j+1)*((4/27:ℝ)^(j+2)+((j+2:Nat):ℝ)*(4/27:ℝ)^j) := mul_le_mul size ub nn (by positivity)
      _ = 6*((4/27:ℝ)^2+((j+2:Nat):ℝ))*(8/9:ℝ)^j := by
        rw [show (8/9:ℝ)=6*(4/27) by norm_num,mul_pow,pow_add,pow_succ (6:ℝ)]
        push_cast; ring
      _ ≤ _ := by
        unfold envelope
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        push_cast; linarith

theorem tail (w : ℝ) (hw : 0≤w) (w1 : w≤1) (J : Nat) :
    Summable (fun j : Nat => familyTerm w (J+j+2)) ∧
    0≤(∑' j : Nat,familyTerm w (J+j+2)) ∧
    (∑' j : Nat,familyTerm w (J+j+2))≤54*((J:ℝ)+11)*(8/9:ℝ)^J := by
  let u : ℝ := 8/9
  have small : ‖u‖<1 := by norm_num [u,Real.norm_eq_abs]
  have geo := hasSum_geometric_of_norm_lt_one small
  have arith := hasSum_coe_mul_geometric_of_norm_lt_one small
  have total : HasSum (fun j => envelope (J+j)) (54*((J:ℝ)+11)*u^J) := by
    convert ((arith.add (geo.mul_left ((J:ℝ)+3))).mul_left (6*u^J)) using 1
    · funext j
      unfold envelope; dsimp only [u]; rw [pow_add]; push_cast; ring
    · dsimp only [u]; ring
  have nn (j : Nat) := (majorant w hw w1 (J+j)).1
  have ub (j : Nat) := (majorant w hw w1 (J+j)).2
  have summ := Summable.of_nonneg_of_le nn ub total.summable
  exact ⟨summ,tsum_nonneg nn,(tsum_le_tsum ub summ total.summable).trans_eq total.tsum_eq⟩

end
end CycleSum132
