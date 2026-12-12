import Gate165Network
import Gate165Physical
open Gate165 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Gram170
variable {I : Type} [Fintype I] [DecidableEq I]

theorem sum_indep (w : I → Bool → ℝ) :
    (∑ x : State I,∏ i,w i (x i)) = ∏ i,∑ b,w i b := by
  have e := prod_univ_sum (fun _ : I => (univ : Finset Bool)) w
  rw [Fintype.piFinset_univ] at e
  exact e.symm

-- Bond differences restricted to even parity give periodic spin chains.
theorem chain (J : I → ℝ) :
    (∑ x : State I,(1+∏ i,spin (x i)) * ∏ i,exp (J i*spin (x i))) =
      2^Fintype.card I * ((∏ i,cosh (J i))+(∏ i,sinh (J i))) := by
  have e (a : ℝ) : (∑ b : Bool,exp (a*spin b))=2*cosh a := by
    simp [Fintype.sum_bool,spin,cosh_eq];ring
  have f (a : ℝ) : (∑ b : Bool,spin b*exp (a*spin b))=2*sinh a := by
    simp [Fintype.sum_bool,spin,sinh_eq];ring
  simp only [add_mul,one_mul,←prod_mul_distrib,sum_add_distrib]
  rw [sum_indep (fun i b => exp (J i*spin b)),sum_indep (fun i b => spin b*exp (J i*spin b))]
  simp only [e,f,prod_mul_distrib,prod_const,card_univ,mul_add]

def wall (a : ℝ) (x : State I) := ∏ i,if x i then 1 else a

theorem even_wall (a : ℝ) :
    (∑ x : State I,(1+∏ i,spin (x i))*wall a x) =
      (a+1)^Fintype.card I + (a-1)^Fintype.card I := by
  simp only [wall,add_mul,one_mul,←prod_mul_distrib,sum_add_distrib]
  rw [sum_indep (fun _ b => if b then 1 else a),sum_indep (fun _ b => spin b*(if b then 1 else a))]
  simp only [Fintype.sum_bool,spin,Bool.false_eq_true,if_false,if_true,neg_mul,
    one_mul,prod_const,card_univ,sub_eq_add_neg]
  rw [add_comm (1:ℝ),add_comm (-1:ℝ)]

theorem all_walls (C S : ℝ) (p : ℕ) :
    (∑ x : State I,(1+∏ i,spin (x i))*
        (if x=nilState I then (C^Fintype.card I+S^Fintype.card I)^p else wall (C^p) x)) =
    (C^p+1)^Fintype.card I + (C^p-1)^Fintype.card I +
      2*((C^Fintype.card I+S^Fintype.card I)^p-(C^p)^Fintype.card I) := by
  rw [←even_wall]
  have h (x : State I) :
      (if x=nilState I then (C^Fintype.card I+S^Fintype.card I)^p else wall (C^p) x) =
      wall (C^p) x + if x=nilState I then
        (C^Fintype.card I+S^Fintype.card I)^p-(C^p)^Fintype.card I else 0 := by
    split
    · subst x
      simp [wall,nilState]
    · rw [add_zero]
  simp only [h,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  simp [nilState,spin,two_mul,add_mul]

#print axioms chain
#print axioms even_wall
#print axioms all_walls
end Gram170
