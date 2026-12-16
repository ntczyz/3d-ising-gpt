import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Uniform control of the first winding feedback. Inputs x,y,z are
the three pairings for the first distinguished spin and a,b,c those
for the second. j,k are minus half the fourth cumulants. -/
namespace Feedback189
open Finset
open scoped BigOperators
noncomputable section
def off (x y z a b c : ℝ) := (x*(b+c)+y*(a+c)+z*(a+b))/6
def kernel (x y z a b c j k : ℝ) :=
    ((x+y+z-2*j)*(a+b+c-2*k)-(x*a+y*b+z*c))/6

theorem cancellation (x y z a b c j k : ℝ) :
    kernel x y z a b c j k =
    off (x-j) (y-j) (z-j) (a-k) (b-k) (c-k) - j*k/3 := by
  unfold kernel off
  ring

theorem monotone_off {x y z a b c X Y Z A B C : ℝ}
    (l : 0≤x) (m : 0≤y) (n : 0≤z) (s : 0≤a) (t : 0≤b) (u : 0≤c)
    (x' : x≤X) (y' : y≤Y) (z' : z≤Z) (a' : a≤A) (b' : b≤B) (c' : c≤C) :
    off x y z a b c ≤ off X Y Z A B C := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ)≤6)
  exact add_le_add (add_le_add
    (mul_le_mul x' (add_le_add b' c') (add_nonneg t u) (l.trans x'))
    (mul_le_mul y' (add_le_add a' c') (add_nonneg s u) (m.trans y')))
    (mul_le_mul z' (add_le_add a' b') (add_nonneg s t) (n.trans z'))

theorem bounds {x y z a b c j k : ℝ}
    (p : 0≤j) (q : 0≤k) (l : j≤x) (m : j≤y) (n : j≤z)
    (s : k≤a) (t : k≤b) (u : k≤c) :
    -(off x y z a b c)/3 ≤ kernel x y z a b c j k ∧
    kernel x y z a b c j k ≤ off x y z a b c := by
  have lower := monotone_off p p p q q q l m n s t u
  have e : off j j j k k k = j*k := by unfold off; ring
  rw [e] at lower
  have l' := sub_nonneg.mpr l
  have m' := sub_nonneg.mpr m
  have n' := sub_nonneg.mpr n
  have s' := sub_nonneg.mpr s
  have t' := sub_nonneg.mpr t
  have u' := sub_nonneg.mpr u
  have lo := monotone_off le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl l' m' n' s' t' u'
  rw [show off 0 0 0 0 0 0=0 by norm_num [off]] at lo
  have hi := monotone_off l' m' n' s' t' u' (sub_le_self x p)
      (sub_le_self y p) (sub_le_self z p) (sub_le_self a q) (sub_le_self b q) (sub_le_self c q)
  rw [cancellation]
  constructor
  · linarith only [lo,lower]
  · linarith only [hi,mul_nonneg p q]

theorem aggregate {I : Type*} (S : Finset I) (w f g : I → ℝ)
    (pos : ∀ i ∈ S, 0≤w i)
    (point : ∀ i ∈ S, -g i/3 ≤ f i ∧ f i ≤ g i) :
    -(∑ i ∈ S,w i*g i)/3 ≤ ∑ i ∈ S,w i*f i ∧
    (∑ i ∈ S,w i*f i) ≤ ∑ i ∈ S,w i*g i := by
  constructor
  · rw [←sum_neg_distrib,Finset.sum_div]
    refine sum_le_sum ?_
    intro i hi
    have h := mul_le_mul_of_nonneg_left (point i hi).1 (pos i hi)
    linarith
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (point i hi).2 (pos i hi)

#print axioms cancellation
#print axioms bounds
#print axioms aggregate
end
end Feedback189
