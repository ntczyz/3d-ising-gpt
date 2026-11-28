import Overlap64
namespace Wrap65

theorem axes (z : ℕ → ℕ → ℤ) (h : ∀ i j,
    z i j + z (i+1) (j+1) = z (i+1) j + z i (j+1)) :
    ∀ i j, z i j = z i 0 + z 0 j - z 0 0 := by
  intro i
  induction i with
  | zero => intro j; omega
  | succ i ih =>
    intro j
    induction j with
    | zero => omega
    | succ j prev =>
      have hj := h i j
      have h₁ := ih j
      have h₂ := ih (j+1)
      omega

-- Per-site pieces: sum over four neighbors, then divide by two for edges.
theorem square_excess (a b : ℤ) :
    (a+b)^2 = a^2 + b^2 + 2*a*b := by ring

open scoped BigOperators
theorem summed_excess {ι : Type*} [Fintype ι] (x y : Equiv.Perm ι)
    (s : ι → ℤ) (balance : ∑ i, s i = 0) :
    (∑ i, 2*(3*(1+s i)*s i+(1+s i)*(1+s (x i))+(1+s i)*(1+s (y i))-2)) =
      ∑ i, (2*(s i)^2+(s i+s (x i))^2+(s i+s (y i))^2) := by
  have hx := Equiv.sum_comp x (fun i => s i ^ 2)
  have hy := Equiv.sum_comp y (fun i => s i ^ 2)
  have hxs := Equiv.sum_comp x s
  have hys := Equiv.sum_comp y s
  have point : ∀ i, 2*(3*(1+s i)*s i+(1+s i)*(1+s (x i))+(1+s i)*(1+s (y i))-2) =
      2*(s i)^2+(s i+s (x i))^2+(s i+s (y i))^2 +
      (2*(s i)^2+10*s i-(s (x i))^2+2*s (x i)-(s (y i))^2+2*s (y i)) := by
    intro i; ring
  simp_rw [point]
  rw [Finset.sum_add_distrib]

  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

-- a,b include the incoming and outgoing positive one-column messages
-- as well as the fields of the two fixed corners of a face.
theorem corner_det (a b q : ℝ) :
    (a+b*q^2)*(a*q^2+b)-(q*(a+b))^2 = a*b*(1-q^2)^2 := by ring
theorem distinguish (a b q : ℝ) (ha : 0<a) (hb : 0<b) (hq : 0<q) (ht : q<1) :
    (q*(a+b))^2 < (a+b*q^2)*(a*q^2+b) := by
  have h : 0 < 1-q^2 := by nlinarith [mul_pos (sub_pos.mpr ht) (show 0<1+q by linarith)]
  linarith [corner_det a b q, mul_pos (mul_pos ha hb) (pow_pos h 2)]

-- Total affinity of successive binary observations contracts if both
-- conditional overlaps are bounded at every extension of a shared prefix.
theorem affinity_step (w p m k : ℝ) (hw : 0 ≤ w) (hb : p+m ≤ k) :
    w*p+w*m ≤ w*k := by rw [←mul_add]; exact mul_le_mul_of_nonneg_left hb hw

end Wrap65
