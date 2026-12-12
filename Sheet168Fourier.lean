import Sheet168
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Sheet168
variable {I : Type} [Fintype I] [DecidableEq I]

def power (a : ℝ) (x : State I) := ∏ i,if x i then a else 1
def fieldProduct (a : ℝ) (f : State I) := ∏ i,(1+a*spin (f i))

theorem independent (a : ℝ) (f : State I) :
    ∑ x,power a x * chi x f = fieldProduct a f := by
  let w (i : I) (e : Bool) : ℝ := if e then a*spin (f i) else 1
  have e := prod_univ_sum (fun _ : I => (univ : Finset Bool)) w
  rw [Fintype.piFinset_univ] at e
  rw [show fieldProduct a f = ∏ i,∑ b,w i b by
        apply prod_congr rfl; intro i _; simp [Fintype.sum_bool,w,add_comm]]
  rw [e]
  refine sum_congr ?_ (fun x _ => ?_)
  · ext x; simp
  rw [chi_sym,power,chi,occupied,sign,prod_filter,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases x i <;> simp [w]

theorem cancel (D : State I → State I) (b : ℝ) (x z : State I)
    (d : ∀ f,D (xorState f z)=D f) (n : chi x z= -1) :
    ∑ f,chi x f * power b (D f)=0 := by
  have h : Function.Involutive (fun f => xorState f z) := by
    intro f
    funext i
    simp only [xorState]
    cases f i <;> cases z i <;> rfl
  have e := Equiv.sum_comp (Equiv.ofBijective _ h.bijective)
    (fun f => chi x f*power b (D f))
  change (∑ f,chi x (xorState f z)*power b (D (xorState f z)))=_ at e
  have j (f : State I) : chi x (xorState f z)=chi x f*chi x z := by
    rw [chi_sym,chi_sym x f,chi_sym x z]
    simp only [chi,sign,xorState,spin_xor,prod_mul_distrib]
  simp only [j,n,d,mul_neg_one,neg_mul,sum_neg_distrib] at e
  linarith

theorem project_sheet (R : Finset (State I)) (D : State I → State I) (a b : ℝ)
    (w : ∀ x,x∉R → ∃ z, (∀ f,D (xorState f z)=D f) ∧ chi x z= -1) :
    (∑ x ∈ R, ∑ f,power a x * chi x f * power b (D f)) =
      ∑ f, fieldProduct a f * power b (D f) := by
  simp only [←independent, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_subset (subset_univ R) ?_
  intro x _ hx
  obtain ⟨z,d,n⟩ := w x hx
  simp only [mul_assoc,←mul_sum,cancel D b x z d n,mul_zero]

theorem thermal (K : ℝ) (f p : State I) :
    fieldProduct (alpha K) f * power (beta K) p * (Real.cosh (4*K))^(2*Fintype.card I) =
      ∏ i,Real.exp (4*K*spin (f i) + Real.log (Real.cosh (4*K))*spin (p i)) := by
  simp only [←cell,prod_mul_distrib,prod_const,card_univ,←pow_mul,fieldProduct,power]

#print axioms independent
#print axioms project_sheet
#print axioms thermal
end Sheet168

