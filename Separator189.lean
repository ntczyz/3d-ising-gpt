import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Second-order interface between arbitrary finite sets of spins.
C can be the ring of series in all other bond weights. Numbered
slots for the two contacts make the coefficient twice the ordinary
quadratic coefficient. No distinctness of their endpoint sites is
assumed. -/
namespace Separator189
open Finset
open scoped BigOperators
variable {C S E : Type*} [CommRing C] [Fintype S] [Fintype E] [DecidableEq E]

def mean (p O : S → C) := ∑ s, p s * O s
def trial (p O : S → C) (X : E → S → C) (i j : E) :=
    mean p (fun s => O s*X i s*X j s)

def cross (p O : S → C) (X : E → S → C) (g : E → E → C) :=
    ∑ i, ∑ j ∈ univ.erase i, trial p O X i j*g i j

def response (p O : S → C) (X : E → S → C) (i j : E) :=
   trial p O X i j - mean p O * trial p (fun _ => 1) X i j

theorem diagonal (p O : S → C) (X : E → S → C)
    (norm : ∑ s, p s=1) (spin : ∀ i s, X i s*X i s = 1) (i : E) :
    response p O X i i = 0 := by
  simp only [response,trial,mean,mul_assoc,spin,mul_one,norm,sub_self]

theorem separation (p O : S → C) (X : E → S → C) (g : E → E → C)
    (norm : ∑ s, p s=1) (spin : ∀ i s, X i s*X i s = 1) :
    cross p O X g-mean p O*cross p (fun _ => 1) X g =
      ∑ i, ∑ j, response p O X i j*g i j := by
  unfold cross
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i hi
  rw [mul_sum,←sum_sub_distrib,←sum_erase_add _ _ hi,diagonal p O X norm spin,zero_mul,add_zero]
  refine sum_congr rfl ?_
  intro j _
  rw [response,sub_mul,mul_assoc]

theorem ratio (a b d e : C) (he : e^2=0) :
    (a+e*b)*(1-e*d)=a+e*(b-a*d) := by
  linear_combination -b*d*he

theorem gluing (p O : S → C) (X : E → S → C) (g : E → E → C)
    (norm : ∑ s, p s=1) (spin : ∀ i s, X i s*X i s = 1)
    (e : C) (he : e^2=0) :
    (mean p O+e*cross p O X g)*(1-e*cross p (fun _ => 1) X g) =
        mean p O + e*(∑ i, ∑ j, response p O X i j*g i j) := by
  rw [ratio _ _ _ e he,separation p O X g norm spin]

theorem next_pair {F : Type*} [Fintype F] (r : E → E → C)
    (s : E → E → F → F → C) (u : F → F → C) :
    (∑ i, ∑ j, r i j*(∑ a, ∑ b, s i j a b*u a b)) =
       ∑ a, ∑ b, (∑ i, ∑ j, r i j*s i j a b)*u a b := by
  simp only [mul_sum,sum_mul,mul_assoc]
  have swap (h : E → F → F → C) :
      (∑ i, ∑ a, ∑ b, h i a b) = ∑ a, ∑ b, ∑ i, h i a b := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [swap]

#print axioms diagonal
#print axioms separation
#print axioms gluing
#print axioms next_pair
end Separator189
