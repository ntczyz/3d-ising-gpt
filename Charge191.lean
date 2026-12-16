import Cut191

/-! Finite truncated weighted coefficient algebra. Edge activity radii
are absorbed in the coefficients. A zero mask erases overflows. -/
namespace Charge191
open Finset
open scoped BigOperators
noncomputable section
open Classical

variable {M : Type*} [Fintype M]

def mass (P : M → ℝ) := ∑ m, |P m|
def mark (w P : M → ℝ) := ∑ m, w m*|P m|

def conv (join : M → M → M) (ok : M → M → Prop) (P Q : M → ℝ) (m : M) :=
  ∑ i, ∑ j, if ok i j ∧ join i j=m then P i*Q j else 0

theorem mass_nonneg (P : M → ℝ) : 0≤mass P :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem mark_nonneg {w : M → ℝ} (pos : ∀ i, 0≤w i) (P : M → ℝ) :
    0≤mark w P := sum_nonneg (fun i _ => mul_nonneg (pos i) (abs_nonneg _))

theorem add_bound {w : M → ℝ} (pos : ∀ i, 0≤w i) (P Q : M → ℝ) :
    mark w (fun i => P i-Q i) ≤ mark w P+mark w Q := by
  rw [mark,mark,mark,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (pos i)

theorem mass_sub (P Q : M → ℝ) :
    mass (fun i => P i-Q i) ≤ mass P+mass Q := by
  simpa only [mark,mass,one_mul] using add_bound (fun _ => le_of_lt zero_lt_one) P Q

theorem conv_bound (join : M → M → M) (ok : M → M → Prop)
    {w : M → ℝ} (pos : ∀ i, 0≤w i) (P Q : M → ℝ) :
    mark w (conv join ok P Q) ≤ ∑ i, ∑ j, w (join i j)*|P i| * |Q j| := by
  let A := fun m i j => if ok i j ∧ join i j=m then P i*Q j else (0:ℝ)
  have h (m : M) :
      w m*|conv join ok P Q m| ≤ ∑ i, ∑ j, w m*|A m i j| := by
    rw [show (∑ i, ∑ j, w m*|A m i j|) = w m*(∑ i, ∑ j, |A m i j|)
        from by simp only [mul_sum]]
    apply mul_le_mul_of_nonneg_left _ (pos m)
    apply le_trans (abs_sum_le_sum_abs _ _)
    exact sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum (s:=univ) (fun m _ => h m))
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  by_cases g : ok i j
  · rw [sum_eq_single (join i j)]
    · simp [A,g,abs_mul,mul_assoc]
    · intro m _ h
      simp [A,h.symm]
    · simp
  · simp [A,g]
    exact mul_nonneg (mul_nonneg (pos _) (abs_nonneg _)) (abs_nonneg _)

theorem convolution (join : M → M → M) (ok : M → M → Prop)
    {w : M → ℝ} (pos : ∀ i, 0≤w i)
    (sub : ∀ i j, w (join i j) ≤ w i + w j) (P Q : M → ℝ) :
    mark w (conv join ok P Q) ≤ mark w P*mass Q + mass P*mark w Q := by
  apply le_trans (conv_bound join ok pos P Q)
  simp only [mark,mass,sum_mul,mul_sum,←sum_add_distrib]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub j i) (abs_nonneg (P j))) (abs_nonneg (Q i))
  linarith only [h]

theorem mass_mul (join : M → M → M) (ok : M → M → Prop) (P Q : M → ℝ) :
    mass (conv join ok P Q) ≤ mass P*mass Q := by
  have h := conv_bound join ok (fun _ => le_of_lt zero_lt_one) P Q
  rw [sum_comm] at h
  simpa only [mark,mass,one_mul,sum_mul,mul_sum] using h

#print axioms add_bound
#print axioms mass_sub
#print axioms conv_bound
#print axioms convolution
#print axioms mass_mul
end
end Charge191
