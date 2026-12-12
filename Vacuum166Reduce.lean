import Vacuum166Coeff
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Vacuum166

theorem one_char (x : State Port) (j : Port) : chi x (rep true j) = spin (x j) := by
  change chi x (turn j (nilState Port)) = _
  rw [chi_sym,chi_turn]
  change spin (x j) * sign (occupied x) (nilState Port) = _
  rw [sign_nil,mul_one]

theorem two_char (x : State Port) (j : Port) :
    chi x (rep false j) = spin (x 0) * spin (x j) := by
  change chi x (jump 0 j (nilState Port)) = _
  rw [chi_sym,chi_jump]
  change spin (x 0) * spin (x j) * sign (occupied x) (nilState Port) = _
  rw [sign_nil,mul_one]

theorem constant_term (a : ℝ) (x : State Port) :
    ∑ j : Port,(if j=0 then a else 0) * (spin (x 0)*spin (x j)) = a := by
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,←sq,spin_sq,mul_one]

theorem reduce {x : State Port} {d : Port} (h : ok x d) (t : ℝ) :
    (∑ r : Bool × Port, orbit t x (rep r.1 r.2)) =
      (16:ℝ) * formula (wt d) d t x := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [eval_orbit h,triple_one,triple_two,one_char,two_char,
    ←mul_sum,add_mul,sum_add_distrib,constant_term,formula]
  ring

#print axioms reduce
end Vacuum166
