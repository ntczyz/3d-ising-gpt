import Dirichlet202

namespace Boundary214
open Dirichlet202 Poisson202 Finset
open scoped ComplexConjugate
noncomputable section

def radial (n : ℕ) (r : ℝ) (z : ℂ) := (1-r^2) * Complex.normSq (A ((r:ℂ)*z) n)

theorem radialIdentity (r : ℝ) (z : ℂ) (n : ℕ) (hu : Complex.abs z = 1)
    (hr : 0 ≤ r) (h : r < 1) :
    radial n r z = P r (chord z) * Complex.normSq (1 - ((r:ℂ)*z)^n) := by
  have hz : Complex.normSq z = 1 := by rw [← Complex.sq_abs,hu,one_pow]
  have q : Complex.normSq (1-(r:ℂ)*z) = (1-r)^2+r*chord z := by
    rw [Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_ofReal,hz,
      one_mul,Complex.conj_re,chord,Complex.normSq_sub,hz,map_one,map_one,mul_one,
      Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
    ring
  have d : 0 < (1-r)^2+r*chord z := by
    have a : 0 ≤ chord z := Complex.normSq_nonneg _
    have b : 0 < 1-r := by linarith
    positivity
  have f := congrArg Complex.normSq (geom_sum_mul_neg ((r:ℂ)*z) n)
  rw [Complex.normSq_mul,q] at f
  rw [radial,P,A,← f]
  field_simp
  exact mul_assoc _ _ _

theorem chord_range (w : ℂ) (h : Complex.abs w ≤ 1/2) :
    1/4 ≤ Complex.normSq (1-w) ∧ Complex.normSq (1-w) ≤ 9/4 := by
  have t := (abs_le.mp (Complex.abs_re_le_abs w))
  rw [Complex.normSq_sub,map_one,one_mul,Complex.conj_re,← Complex.sq_abs]
  constructor <;> nlinarith

theorem radialBound (r : ℝ) (z : ℂ) (n : ℕ) (hu : Complex.abs z = 1)
    (hr : 0 ≤ r) (h : r < 1) (half : r ^ n ≤ 1/2) :
    P r (chord z) ≤ 4*radial n r z ∧ radial n r z ≤ 9/4*P r (chord z) := by
  have hw : Complex.abs (((r:ℂ)*z)^n) ≤ 1/2 := by
    rw [Complex.abs_pow,map_mul,Complex.abs_ofReal,abs_of_nonneg hr,hu,mul_one]
    exact half
  have p : 0 ≤ P r (chord z) := by
    have a : 0 ≤ chord z := Complex.normSq_nonneg _
    exact div_nonneg (by nlinarith) (by positivity)
  rw [radialIdentity r z n hu hr h]
  obtain ⟨l,u⟩ := chord_range _ hw
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l p]
  · linarith only [mul_le_mul_of_nonneg_left u p]

theorem half_r (n : ℕ) (hn : 2 ≤ n) : (1-1/(n:ℝ))^n ≤ 1/2 := by
  have a : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have b : 0 < (n:ℝ) := by linarith
  have l : 0 ≤ 1-1/(n:ℝ) := sub_nonneg.mpr ((div_le_one b).mpr (by linarith))
  have p := one_add_mul_le_pow (by linarith [show 0 < 1/(n:ℝ) from by positivity] :
      (-2:ℝ) ≤ 1/n) n
  rw [mul_one_div,div_self b.ne'] at p
  have i : (1-1/(n:ℝ))*(1+1/n) ≤ 1 := by nlinarith [sq_nonneg (1/(n:ℝ))]
  have j := pow_le_pow_left (mul_nonneg l (by positivity)) i n
  rw [mul_pow,one_pow] at j
  linarith [mul_le_mul_of_nonneg_left p (pow_nonneg l n)]

#print axioms radialIdentity
#print axioms chord_range
#print axioms radialBound
#print axioms half_r
end
end Boundary214
