import Pin223
set_option autoImplicit false
namespace Field223
open Finset Real
variable {V : Type} [DecidableEq V] [Fintype V] {S : Finset V} {i : V}
theorem pairFold (J : V→V→ℝ) (h c : V→ℝ) (r : i∉S) (F : ℝ→ℝ) :
    2*raw (insert i S) J h c F = exp (J i i)*(exp (h i)*
      raw S J (pin J h i 1) c (fun z=>F (z+c i)) +
      raw S J (pin J h i (-1)) c (fun z=>F (z-c i))/exp (h i)) := by
  let P := fun s=>weight (insert i S) J h s*F (linear (insert i S) c s)
  have y : 2*raw (insert i S) J h c F = ∑s,(P s+P (swap i s)) := by
    have z : (∑s,P (swap i s))=∑s,P s := Equiv.sum_comp (reverseAt i) P
    rw [sum_add_distrib,z,two_mul];rfl
  rw [y]
  simp only [raw,mul_sum,sum_div,←sum_add_distrib]
  refine sum_congr rfl ?_
  intro s _
  have k : spin s i=1 ∨ spin s i= -1 := by unfold spin;split <;> simp
  have h1 := vanishSwap J (pin J h i 1) c r s
  have h2 := vanishSwap J (pin J h i (-1)) c r s
  dsimp only [P]
  rcases k with k|k
  · have q : spin (swap i s) i= -1 := by rw [spinSwap,k]
    rw [fixedTerm J h c r s _ k,fixedTerm J h c r _ _ q,h2.1,h2.2]
    simp only [mul_one,one_mul,mul_neg_one,neg_one_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv]
    ring
  · have q : spin (swap i s) i=1 := by rw [spinSwap,k,neg_neg]
    rw [fixedTerm J h c r s _ k,fixedTerm J h c r _ _ q,h1.1,h1.2]
    simp only [mul_one,one_mul,mul_neg_one,neg_one_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv]
    ring

#print axioms pairFold
end Field223
