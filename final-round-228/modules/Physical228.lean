import Cubic228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

variable (L:ℕ) [NeZero L]

/-- S consists of the minus spins. Each site has three outgoing periodic bonds. -/
def cubicZ (K h:ℝ) :=
  ∑S:Finset (Tor L),exp (K*(3*(Fintype.card (Tor L):ℝ)-2*edges L S)
    +h*((Fintype.card (Tor L):ℝ)-2*S.card))

theorem torCount : Fintype.card (Tor L)=L^3 := by
  simp [Tor,Fintype.card_fun,ZMod.card]

theorem flipZ (K h:ℝ) : cubicZ L K (-h)=cubicZ L K h := by
  have a (S:Finset (Tor L)) : edges L (Sᶜ)=edges L S := by
    simp only [edges,cutSize,mem_compl,not_iff_not]
  unfold cubicZ
  apply sum_bij' (fun S _=>Sᶜ) (fun S _=>Sᶜ) (fun _ _=>mem_univ _) (fun _ _=>mem_univ _)
    (fun S _=>compl_compl S) (fun S _=>compl_compl S)
  intro S _
  rw [a,card_compl,Nat.cast_sub (card_le_univ _)]
  congr 1
  ring

theorem normalizedZ (K h:ℝ) :
    cubicZ L K h=exp ((3*K+|h|)*Fintype.card (Tor L))*
      gas Finset.card (edges L) (exp (-2*K)) (exp (-2*|h|)) := by
  have z : cubicZ L K h=cubicZ L K |h| := by
    rcases le_total 0 h with v|v
    · rw [abs_of_nonneg v]
    · rw [abs_of_nonpos v,flipZ]
  rw [z,cubicZ,gas,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add]
  congr 1
  ring

theorem realPressure (K h:ℝ) :
    log (cubicZ L K h)/Fintype.card (Tor L)=3*K+|h|+
      log (gas Finset.card (edges L) (exp (-2*K)) (exp (-2*|h|)))/Fintype.card (Tor L) := by
  have p : 0<gas Finset.card (edges L) (exp (-2*K)) (exp (-2*|h|)) :=
    gasPos _ _ _ (exp_pos _).le (spinEmpty _ _ _) _
      ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith only [abs_nonneg h])⟩
  have hv : (0:ℝ)<Fintype.card (Tor L) := by exact_mod_cast Fintype.card_pos
  rw [normalizedZ,log_mul (exp_pos _).ne' p.ne',log_exp,add_div,mul_div_cancel_right₀ _ hv.ne']

#print axioms torCount
#print axioms flipZ
#print axioms normalizedZ
#print axioms realPressure

end Audit228
end
