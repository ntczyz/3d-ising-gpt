import Expand214
import Bridge202
namespace Boundary214
open Finset Dirichlet202 Poisson202 Bridge202
noncomputable section
variable {I : Type*} (E : Finset I) (w : I → ℝ) (z : I → ℂ)

theorem magBridge (N : ℕ) (r : ℝ) (one : ∑ i ∈ E,w i=1)
    (hu : ∀ i ∈ E,Complex.abs (z i)=1) :
    (∑ i ∈ E,w i*radial N r (z i)) =
      (1-(r^2)^N)-2*∑ j ∈ range N,tap r N j*moment E w z (j+1) := by
  calc
    _ = ∑ i ∈ E, (w i*(1-(r^2)^N)-2*
        ∑ j ∈ range N,tap r N j*(w i*(-(z i^(j+1)).re))) := by
      apply sum_congr rfl
      intro i hi
      rw [radial_expand _ _ _ (hu i hi),mul_add,← mul_assoc (w i) 2,
        mul_sum,mul_sum,sub_eq_add_neg (_*_) (∑ j ∈ range N, _),←sum_neg_distrib]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [sum_sub_distrib,←sum_mul,one,one_mul,←mul_sum,sum_comm]
      simp only [moment,mul_sum]

theorem capR (N : ℕ) (r : ℝ) (hw : ∀ i∈E,0 ≤ w i)
    (hu : ∀ i ∈ E,Complex.abs (z i)=1) (hr : 0≤r) (h : r<1) (hn : r^N ≤ 1/2) :
    (∑ i ∈ E,w i*P r (chord (z i))) ≤ 4*(∑ i ∈ E,w i*radial N r (z i)) ∧
    (∑ i ∈ E,w i*radial N r (z i)) ≤ 9/4*(∑ i ∈ E,w i*P r (chord (z i))) := by
  have a (i : I) (hi : i∈E) := radialBound r (z i) N (hu i hi) hr h hn
  constructor
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm 4]
    exact mul_le_mul_of_nonneg_left (a i hi).1 (hw i hi)
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm (9/4:ℝ)]
    exact mul_le_mul_of_nonneg_left (a i hi).2 (hw i hi)

theorem capB (n : ℕ) (hn : 2≤n) (h : ∀ i∈E,Complex.abs (z i)=1)
    (hw : ∀ i∈E,0≤w i) :
    0≤ B E w z n ∧ B E w z n ≤ 5/2*(∑ i∈E, w i*P (1-1/n) (chord (z i))) := by
  have a (i : I) (hi : i∈E) := bounds (z i) n (h i hi) hn
  constructor
  · exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (a i hi).1
  · rw [B,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm (5/2:ℝ)]
    exact mul_le_mul_of_nonneg_left (ratio n _ _ (by exact_mod_cast hn)
      (Complex.normSq_nonneg _) (a i hi).2.1 (a i hi).2.2) (hw i hi)

#print axioms magBridge
#print axioms capR
#print axioms capB
end
end Boundary214
