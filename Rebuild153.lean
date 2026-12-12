import Uniform153
open Finset Real
open scoped BigOperators
noncomputable section
namespace Disjoint153
variable {U : Type*} [Fintype U] [DecidableEq U]
variable {A : (U → U → ℝ) → ℝ}
def atom (A : (U → U → ℝ) → ℝ) (i j : U) :=
  A (fun a b => if a=i ∧ b=j then 1 else 0)

def marginal (A : (U → U → ℝ) → ℝ) (i : U) := ∑ j,atom A i j
def rebuild (A : (U → U → ℝ) → ℝ) (i j : U) :=
  if marginal A i=0 then (if i=j then 1 else 0) else atom A i j/marginal A i

theorem FlowLaw.finite_sum (a : FlowLaw A) (s : Finset U) (f : U → U → U → ℝ) :
    A (fun x y => ∑ i ∈ s,f i x y) = ∑ i ∈ s,A (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,a.constant]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [a.add (f i) (fun x y => ∑ j ∈ s, f j x y),ih]

theorem FlowLaw.atomic (a : FlowLaw A) (f : U → U → ℝ) :
    A f = ∑ i,∑ j,atom A i j * f i j := by
  let v := fun (i j x y : U) => f i j*(if x=i ∧ y=j then 1 else 0)
  have eq : f=(fun x y => ∑ i,∑ j,v i j x y) := by
    funext x y
    simp [v,mul_ite,ite_and]
  calc
    A f = A (fun x y => ∑ i,∑ j,v i j x y) := congrArg _ eq
    _ = _ := by
      rw [a.finite_sum univ (fun i x y => ∑ j,v i j x y)]
      apply sum_congr rfl
      intro i _
      rw [a.finite_sum univ (v i)]
      apply sum_congr rfl
      intro j _
      exact (a.scale (f i j) (fun x y => if x=i ∧ y=j then 1 else 0)).trans (mul_comm _ _)

theorem FlowLaw.atom_pos (a : FlowLaw A) (i j : U) : 0 ≤ atom A i j :=
  a.pos _ (fun _ _ => by split <;> norm_num)

theorem FlowLaw.mass_pos (a : FlowLaw A) (i : U) : 0≤marginal A i :=
  sum_nonneg fun _ _ => a.atom_pos _ _

theorem FlowLaw.factorize (a : FlowLaw A) (i j : U) :
    marginal A i * rebuild A i j=atom A i j := by
  unfold rebuild
  by_cases h : marginal A i=0
  · have b : atom A i j ≤ marginal A i :=
      single_le_sum (s:=univ) (f:=atom A i) (fun j _ => a.atom_pos _ _) (mem_univ j)
    rw [h,zero_mul]
    exact le_antisymm (a.atom_pos _ _) (b.trans_eq h)
  · rw [if_neg h,mul_div_cancel₀ _ h]

theorem FlowLaw.stoch (a : FlowLaw A) :
    (∀ i j, 0 ≤ rebuild A i j) ∧ (∀ i,∑ j,rebuild A i j=1) := by
  constructor
  · intro i j
    unfold rebuild
    split
    · split <;> norm_num
    · exact div_nonneg (a.atom_pos _ _) (a.mass_pos _)
  · intro i
    by_cases z : marginal A i=0
    · simp [rebuild,z]
    · simp only [rebuild,if_neg z,←sum_div]
      exact div_self z

theorem FlowLaw.represent (a : FlowLaw A) (f : U → U → ℝ) :
    A f=avg (marginal A) (row (rebuild A) f) := by
  rw [a.atomic]
  simp only [avg,row,mul_sum,←mul_assoc,a.factorize]

theorem FlowLaw.marginal_value (a : FlowLaw A) (f : U → ℝ) :
    A (fun i _ => f i)=avg (marginal A) f := by
  rw [a.atomic]
  simp only [avg,marginal,sum_mul]

#print axioms FlowLaw.atomic
#print axioms FlowLaw.stoch
#print axioms FlowLaw.represent
end Disjoint153
