import Kernel202
namespace Poisson202
open Finset Kernel202
open scoped BigOperators
noncomputable section

/-- d is the squared chord length, F the nonnegative Fejer kernel and
r=1-1/n. Using separate bounds on F and d*F loses no log n. -/
def P (r d : ℝ) := (1-r^2)/((1-r)^2+r*d)

theorem ratio (n F d : ℝ) (hn : 2≤n) (hd : 0≤d) (h : F≤n) (j : d*F ≤ 4/n) :
    F≤5/2*P (1-1/n) d := by
  have p : 0<n := by linarith
  have hl : 1/n≤1 := (div_le_one p).2 (by linarith)
  have r : 0≤1-1/n := by linarith
  have a : (1/n)*n=1 := by field_simp
  have b : 0<(1-(1-1/n))^2+(1-1/n)*d := by rw [sub_sub_cancel];positivity
  unfold P
  rw [←mul_div_assoc,le_div_iff b,sub_sub_cancel]
  have x : F*(1/n)^2≤1/n := by
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (1/n)),congrArg (fun y => y*(1/n)) a]
  have y := mul_le_mul_of_nonneg_left j r
  rw [show (4:ℝ)/n=4*(1/n) by ring] at y
  linarith only [x,y,sq_nonneg (1/n)]

theorem average {I : Type*} (E : Finset I) (w d F : I → ℝ)
    (n : ℝ) (hn : 2≤n) (hw : ∀ i∈E,0≤w i) (hd : ∀ i ∈ E,0≤d i)
    (hf : ∀ i∈E,0≤F i ∧ F i≤n ∧ d i*F i≤4/n)
    (mag : ∑ i∈E,w i*P (1-1/n) (d i)≤1) :
    0≤∑ i∈E,w i*F i ∧ (∑ i∈E,w i*F i)≤5/2 := by
  constructor
  · exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (hf i hi).1
  calc
    _ ≤ ∑ i∈E,5/2*(w i*P (1-1/n) (d i)) := by
      apply sum_le_sum
      intro i hi
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ratio n _ _ hn (hd i hi) (hf i hi).2.1 (hf i hi).2.2) (hw i hi)
    _ ≤ _ := by rw [←mul_sum];linarith only [mag]

#print axioms ratio
#print axioms average
end
end Poisson202
