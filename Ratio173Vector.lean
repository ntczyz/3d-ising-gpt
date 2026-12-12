import Ratio173
open Gate165 Modes171 Perron172 Finset Classical
open scoped BigOperators
noncomputable section
namespace Ratio173
variable {I E : Type} [Fintype I] [LinearOrder I] [Fintype E] [DecidableEq E]

theorem transfer_bound (M : State I → State I → ℝ) (L : ℝ) (p : 0<L)
    (w : State I → ℝ) (nw : ∀ i,0≤w i) (e : ∀ i,act M w i=L*w i)
    (k : State I) (c : ℝ) (b : ∀ i j,c*M i j ≤ M (xorState k i) j) (i : State I) :
    c*w i ≤ w (xorState k i) := by
  apply le_of_mul_le_mul_left _ p
  rw [mul_left_comm,←e,←e,act,act,mul_sum]
  exact sum_le_sum (fun j _ => by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (b i j) (nw j))

theorem project_bound (H : Finset (State I)) (c : closed H) (f : Tensor I)
    (k : State I) (r : ℝ) (b : ∀ i,r*walsh f i ≤ walsh f (xorState k i)) :
    r*(∑ x ∈ H,f x) ≤ ∑ x ∈ H,chi k x*f x := by
  have u : ∑ x ∈ H,chi (nilState I) x*f x=∑ x ∈ H,f x := by
    simp [chi,sign,nilState,spin]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^Fintype.card I by positivity)
  rw [mul_left_comm,←u,restriction H c,restriction H c,mul_sum]
  conv_rhs => rw [←Equiv.sum_comp (Equiv.ofBijective _ (shift k).bijective)]
  apply sum_le_sum
  intro i _
  change _ ≤ walsh f (xorState k i) *
    (if annihilator H (xorState k (xorState k i)) then (H.card:ℝ) else 0)
  have z : xorState (nilState I) i=i := by funext j; simp [xorState,nilState]
  rw [shift k i,z,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (b i) (by split <;> positivity)

variable (l r : E → I)

theorem quantitative (t K L : ℝ) (p : 0<t) (u : t<1) (g : 0<K) (pos : 0<L)
    (f : Tensor I) (nn : ∀ i,0≤walsh f i)
    (e : ∀ i,act (layerT l r t K) f i=L*f i)
    (H : Finset (State I)) (c : closed H) (k : State I)
    (s : Finset E) (boundary : ∀ x : State I,(∏ i ∈ s,spin (x (l i))*spin (x (r i)))=chi x k) :
    t^s.card * (∑ x ∈ H,f x) ≤ ∑ x ∈ H,chi k x * f x := by
  let q : State E := fun i => decide (i∈s)
  have w (x : State I) : expansion l r q x=chi x k := by
    simp only [expansion,q,decide_eq_true_eq,←prod_filter,filter_mem_eq_inter,univ_inter,boundary]
  have d : coeff t q = t^s.card := by
    simp only [coeff,q,decide_eq_true_eq,←prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  rw [←d]
  apply project_bound H c
  exact transfer_bound _ _ (by unfold scale; positivity) (walsh f) nn
    (eigen_transform (d:=horizontal l r t) (v:=energyT K) e) k _ (row l r t K p u g k q w)

#print axioms transfer_bound
#print axioms project_bound
#print axioms quantitative
end Ratio173
