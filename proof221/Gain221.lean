import Parallel221
set_option autoImplicit false
namespace Interval221

theorem P_gain (x y z : ℝ) (a : 0≤x) (b : x≤y) (c : y≤1) (d : 0≤z) (e : z≤1) :
    (1-z)*(y-x)≤(P y z-P x z)*(1+z) ∧ P y z-P x z≤y-x ∧ 0≤P y z-P x z := by
  let D := (1+x*z)*(1+y*z)
  let G := P y z-P x z
  have k := le_trans a b
  have u : 1≤D := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (mul_nonneg a d)) (le_add_of_nonneg_right (mul_nonneg k d))
  have v : D≤(1+z)*(1+z) := by
    have h := mul_le_of_le_one_left d (le_trans b c)
    have i := mul_le_of_le_one_left d c
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have g : G*D=(y-x)*(1-z^2) := P_gap _ _ _ a k d
  have dy := sub_nonneg.mpr b
  have pos : 0≤G := by
    apply (mul_nonneg_iff_of_pos_right (lt_of_lt_of_le zero_lt_one u)).mp
    rw [g]
    exact mul_nonneg dy (by nlinarith)
  refine ⟨?_,?_,pos⟩
  · apply (mul_le_mul_right (show 0<1+z by positivity)).mp
    change _≤G*(1+z)*(1+z)
    rw [mul_assoc G]
    apply le_trans _ (mul_le_mul_of_nonneg_left v pos)
    rw [g]
    exact le_of_eq (by ring)
  · have h := le_mul_of_one_le_right pos u
    rw [g] at h
    exact le_trans h (mul_le_of_le_one_right dy (by nlinarith [sq_nonneg z]))

theorem restricted (x y z r : ℝ) (a : 0≤x) (b : x≤y) (c : y≤1) (d : 0≤z) (e : z≤1)
    (h : r*(1+z)≤1-z) : r*(y-x)≤P y z-P x z ∧ P y z-P x z≤y-x := by
  have f := P_gain _ _ _ a b c d e
  refine ⟨?_,f.2.1⟩
  apply (mul_le_mul_right (show 0<1+z by positivity)).mp
  rw [mul_right_comm]
  exact le_trans (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr b)) f.1

theorem step (x y z : ℝ) (a : 0≤x) (b : x≤y) (c : y≤1) (d : 0≤z) (e : z≤1/2) :
    (y-x)/3≤P y z-P x z ∧ P y z-P x z≤y-x := by
  rw [div_eq_inv_mul]
  exact restricted _ _ _ _ a b c d (by linarith) (by norm_num;linarith)

theorem third (x y z : ℝ) (a : 0≤x) (b : x≤y) (c : y≤1) (d : 0≤z) (e : z≤1/5) :
    2*(y-x)/3≤P y z-P x z ∧ P y z-P x z≤y-x := by
  rw [show 2*(y-x)/3=(2/3)*(y-x) by ring]
  exact restricted _ _ _ _ a b c d (by linarith) (by linarith)

theorem P_strict (x y z : ℝ) (a : 0≤x) (b : x<y) (c : y≤1) (d : 0≤z) (e : z<1) :
    P x z<P y z := by
  have g := (P_gain _ _ _ a b.le c d e.le).1
  have h := mul_pos (sub_pos.mpr e) (sub_pos.mpr b)
  exact sub_pos.mp (pos_of_mul_pos_left (lt_of_lt_of_le h g) (by positivity))

theorem P_contraction (x y z : ℝ) (a : 0≤x) (b : x≤1) (c : 0≤y) (d : y≤1)
    (e : 0≤z) (f : z≤1) : |P x z-P y z|≤|x-y| := by
  rcases le_total y x with q|q
  · obtain ⟨_,h,k⟩ := P_gain _ _ _ c q b e f
    rw [abs_of_nonneg k,abs_of_nonneg (sub_nonneg.mpr q)]
    exact h
  · obtain ⟨_,h,k⟩ := P_gain _ _ _ a q d e f
    rw [abs_sub_comm,abs_of_nonneg k,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr q)]
    exact h

#print axioms P_gain
#print axioms restricted
#print axioms step
#print axioms third
#print axioms P_strict
#print axioms P_contraction
end Interval221
