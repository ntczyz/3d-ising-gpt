import Line44

namespace Local46

-- A normalized optional interval in a square-zero site activity.
theorem eliminate_leaf {A : Type*} [CommRing A] (y c v : A) (hy : y*y=0) :
    (1+y*c)*(1-y*v) = 1+y*(c-v) := by
  calc _ = 1+y*(c-v)-(y*y)*(c*v) := by ring
       _ = _ := by rw [hy]; ring

theorem vacuum_inverse {A : Type*} [CommRing A] (y v : A) (hy : y*y=0) :
    (1+y*v)*(1-y*v)=1 := by rw [eliminate_leaf y v v hy]; ring

-- Each contact is attached to its own weighted continuation.
theorem contact_sum {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι)
    (w u f : ι → A) :
    (∑ i ∈ s, w i * u i * f i) - (∑ i ∈ s, w i * f i)
    = ∑ i ∈ s, w i * (u i - 1) * f i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

-- Finite past: any repeating positive diagonal contact yields a strict
-- contribution for every number of successive spectator columns.
def propagate {ι : Type*} (s : Finset ι) (k : ι → ι → ℝ) : ℕ → ι → ℝ
  | 0, _ => 1
  | n+1, i => ∑ j ∈ s, k i j * propagate s k n j

theorem propagation_nonneg {ι : Type*} (s : Finset ι) (k : ι → ι → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (n : ℕ) (i : ι) : 0 ≤ propagate s k n i := by
  induction n generalizing i with
  | zero => exact zero_le_one
  | succ n ih =>
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hk i j) (ih j))

theorem repeat_contact {ι : Type*} (s : Finset ι) (k : ι → ι → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (i : ι) (hi : i ∈ s) (n : ℕ) :
    (k i i)^n ≤ propagate s k n i := by
  induction n with
  | zero => simp [propagate]
  | succ n ih =>
    rw [pow_succ, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left ih (hk i i))
      (Finset.single_le_sum (fun j _ => mul_nonneg (hk i j)
        (propagation_nonneg s k hk n j)) hi)

end Local46
