import Walsh43
namespace Patch44
open BigOperators
variable {X Y : Type*}
theorem seam_bound (xx : Finset X) (base sq sign : X → ℝ) (t : ℝ)
    (hb : ∀i∈xx,0≤base i) (hw : ∀i∈xx,0≤sq i)
    (hs : ∀i∈xx,sign i≤1) (ht : 0≤t) :
    (∑ i ∈ xx, base i*sq i*(1+t*sign i)) ≤ (1+t)*(∑ i ∈ xx,base i*sq i) := by
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i hi
  rw [mul_comm (1+t)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left (hs i hi) ht])
    (mul_nonneg (hb i hi) (hw i hi))

def conv (p q : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Finset.range (n+1), p k*q (n-k)
theorem tilt_convolution (p q : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    conv (fun k => u^k*p k) (fun k => u^k*q k) n = u^n*conv p q n := by
  unfold conv;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k hk
  have h : k+(n-k)=n := by have := Finset.mem_range.mp hk;omega
  calc _ = u^(k+(n-k))*(p k*q (n-k)) := by rw [pow_add];ring
       _ = _ := by rw [h]

theorem complement_source (s r mask : Nat) :
    (s ^^^ mask) ^^^ (r ^^^ mask) = s ^^^ r := by
  rw [Nat.xor_assoc, ← Nat.xor_assoc mask r mask, Nat.xor_comm mask r, Nat.xor_assoc r mask mask]
  simp

-- Uniform bounds on canonical pressures imply the same bound on their dual
-- optima. The upper endpoint can use the patch minimizer.
theorem dual_gap (F G : ℝ → ℝ) (a e x y : ℝ)
    (upper : ∀z, G z ≤ F z + e) (lower : ∀z,F z≤G z)
    (small : ∀z,F x-a*x≤F z-a*z) (large : ∀z,G y-a*y≤G z-a*z) :
    F x-a*x ≤ G y-a*y ∧ G y-a*y ≤ F x-a*x+e := by
  constructor
  · linarith [small y,lower y]
  · linarith [large x,upper x]

-- Pair a spin history with its global reversal, giving the even-sector
-- character of the two aligned configurations.
theorem aligned_even (j : Nat) : (1:ℝ)+(-1:ℝ)^(2*j)=2 := by
  rw [pow_mul];norm_num
end Patch44

