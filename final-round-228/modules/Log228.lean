import Tail228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

theorem finiteLog (z : I→ℝ) (e : ∀i,z i∈Set.Ico 0 1) (w : ℝ) (a : w∈Set.Icc 0 1) :
    HasSum (term (mom z) w) ((∑i,-log (den w (z i)))/(2*Fintype.card I)) := by
  have h (i : I) (_ : i∈(univ:Finset I)) :
      HasSum (fun k:ℕ=>(w*z i)^(k+1)/((k:ℝ)+1)) (-log (den w (z i))) := by
    apply hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_nonneg (mul_nonneg a.1 (e i).1)]
    exact (mul_le_of_le_one_left (e i).1 a.2).trans_lt (e i).2
  apply ((hasSum_sum h).div_const (2*(Fintype.card I:ℝ))).congr_fun
  intro k
  simp only [term,mom,mul_pow,←sum_div,←mul_sum]
  generalize (∑ i,z i^(k+1))=d
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem gasIdentity [Nonempty I] (z : I→ℝ) (e : ∀i,z i∈Set.Ico 0 1)
    (Q : ℝ→ℝ) (f : fold z Q) (p : ∀t,t∈Set.Icc (0:ℝ) 1 → 0<Q t)
    (u : ℝ) (a : u∈Set.Icc 0 1) :
    log (Q (fug u))/Fintype.card I=log 2-log (1+u)-∑' k,term (mom z) (1-u^2) k := by
  have g := logFold z Q e f p u a
  unfold potential at g
  have v : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [(finiteLog z e _ (wave _ a)).tsum_eq,sum_neg_distrib]
  field_simp
  linarith only [congrArg (fun t:ℝ=>t*Fintype.card I) g]

#print axioms finiteLog
#print axioms gasIdentity

end Audit228
end
