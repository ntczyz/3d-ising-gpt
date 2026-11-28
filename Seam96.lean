import Layers95

namespace Seam96
open BigOperators

-- A Gram decomposition of the positive semidefinite input reduces the
-- Schur-product lower bound to the same bound on each of its coordinates.
theorem seam_form {I J : Type*} [Fintype I] [Fintype J]
    (H : I → I → ℝ) (w : J → I → ℝ) (x : I → ℝ) (m : ℝ)
    (h : ∀ z : I → ℝ, m*(∑ i, z i^2) ≤ ∑ i, ∑ k, H i k*z i*z k) :
    m*(∑ i, x i^2*(∑ j, w j i^2)) ≤
      ∑ i, ∑ k, H i k*x i*x k*(∑ j, w j i*w j k) := by
  have A := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h (fun i => x i*w j i))
  calc
    _ = ∑ j, m * ∑ i, (x i*w j i)^2 := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp_rw [mul_pow,Finset.mul_sum]
    _ ≤ _ := A
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring

-- Reversing Cauchy-Schwarz on a positive matrix when row ratios are bounded.
theorem row_envelope (m M a b c s t : ℝ) (mix : 0≤(M+m)*c-a-m*M*b)
    (hs : s^2=a) (ht : t^2=m*M*b) : 2*s*t≤(M+m)*c := by
  nlinarith [sq_nonneg (s-t)]

theorem ratio_form {I : Type*} [Fintype I]
    (F : I → I → ℝ) (a b : I → ℝ) (m M : ℝ)
    (pos : ∀ i j, 0≤F i j) (lo : ∀ i, m*b i≤a i) (hi : ∀ i, a i≤M*b i) :
    0≤ ∑ i, ∑ j, F i j*((a i-m*b i)*(M*b j-a j)) := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (pos i j) (mul_nonneg (sub_nonneg.mpr (lo i)) (sub_nonneg.mpr (hi j)))

-- One binary conditional mismatch costs at least c(1-q) in the overlap sum.
theorem bit_cost (p c q : ℝ) (hc : c≤p) (hq : q≤1) :
    (1-p)+p*q ≤ 1-c*(1-q) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hq)]

end Seam96
