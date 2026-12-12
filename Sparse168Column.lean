import Gate165Sign
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Gate165 Finset Classical Real
open scoped BigOperators
noncomputable section
namespace Sparse168
variable {I : Type} [Fintype I] [DecidableEq I]

def row (u v : Bool) : ℝ := if u=v then 0 else -4*spin u

theorem by_parts (u v : Bool) : row u v = -2*(spin u-spin v) := by
  cases u <;> cases v <;> norm_num [row,spin]

theorem regroup (a b : I → Bool) (prev : I ≃ I) :
    (∑ i,row (a i) (b i)) = ∑ i,row (a i) (b (prev i)) := by
  simp only [by_parts,←mul_sum,sum_sub_distrib]
  rw [Equiv.sum_comp prev (fun i => spin (b i))]

def factor (K : ℝ) (d x : Bool) : ℝ := if d then exp (-4*K*spin x) else 1

theorem two (K : ℝ) (d : Bool) :
    (∑ x,factor K d x) = 2 * (if d then cosh (4*K) else 1) ∧
    (∑ x,spin x * factor K d x) = 2 * (if d then -sinh (4*K) else 0) := by
  cases d <;> simp [Fintype.sum_bool,factor,spin,Real.cosh_eq,Real.sinh_eq,neg_mul]
  constructor <;> ring

theorem distributed (f : I → Bool → ℝ) :
    (∑ x : I → Bool,∏ i,f i (x i)) = ∏ i,∑ b,f i b := by
  have e := prod_univ_sum (fun _ : I => (univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at e
  exact e.symm

theorem column (K : ℝ) (r : Bool) (d : I → Bool) :
    (∑ x : I → Bool,(1+spin r*(∏ i,spin (x i))) * ∏ i,factor K (d i) (x i)) =
    2^Fintype.card I * (cosh (4*K)^(univ.filter (fun i => d i=true)).card +
      spin r * (if ∀ i,d i=true then (-sinh (4*K))^Fintype.card I else 0)) := by
  have eq : (∏ i,if d i then -sinh (4*K) else 0) =
      if ∀ i,d i=true then (-sinh (4*K))^Fintype.card I else 0 := by
    split
    · rename_i h; simp [h]
    · rename_i h
      obtain ⟨i,j⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) (if_neg j)
  simp only [add_mul,one_mul,mul_assoc,←prod_mul_distrib,sum_add_distrib,←mul_sum]
  rw [distributed (fun i => factor K (d i)),
      distributed (fun i b => spin b * factor K (d i) b)]
  simp only [(two K _).1,(two K _).2,prod_mul_distrib,prod_const,card_univ,eq]
  rw [←prod_filter,prod_const]
  ring
#print axioms regroup
#print axioms column
end Sparse168
