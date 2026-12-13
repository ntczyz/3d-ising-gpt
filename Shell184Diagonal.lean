import Shell184Assemble
namespace Shell184
open Finset

/-- A generic mark plus a finite list of corrections at specified offsets. -/
theorem sparse {I : Type} [DecidableEq I] (s : Finset I) (f : I → ℤ) (v : ℤ)
    (outside : ∀ x, x ∉ s → f x = v) (d : I) :
    f d = v + ∑ a ∈ s, if a=d then f a-v else 0 := by
  by_cases h : d ∈ s
  · simp [h]
  · simp [h,outside d h]

/-- The three coordinates of the current displacement are tested separately.
All four exponents are equal precisely at the requested offset. -/
theorem diagonal_index (m : ℕ) (x y z a b c : ℤ) :
    (4*(m+1:ℤ)+x-a=4*(m+1:ℤ) ∧
     4*(m+1:ℤ)+y-b=4*(m+1:ℤ) ∧
     4*(m+1:ℤ)+z-c=4*(m+1:ℤ)) ↔
    x=a ∧ y=b ∧ z=c := by omega

theorem positive_power {i j k l : ℤ} (hi : -1 ≤ i) (hj : -1 ≤ j)
    (hk : -1 ≤ k) (hl : l ≤ 1) : 0 ≤ 4+(i+j+k-l) := by omega

section
variable {R : Type} [CommRing R]
theorem linear_power (m : ℕ) (q c : R) :
    ∃ r : R, (1+c*q)^m = 1 + q*(m*c) + q^2*r := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨r,h⟩ := ih
    refine ⟨m*c^2+r*(1+c*q),?_⟩
    rw [pow_succ,h,Nat.cast_succ]
    ring

/-- The single substitution s=q*(1+8*q) removes the term linear in m,
including its exact power of q. No assertion about uniform higher orders. -/
theorem absorb (m : ℕ) (q N A : R) :
    ∃ r : R, (q*(1+8*q))^m*(N+q*(A-8*m*N)) =
      q^m*(N+q*A) + q^(m+2)*r := by
  obtain ⟨b,h⟩ := linear_power m q (8:R)
  refine ⟨(m*8)*(A-8*m*N) + b*(N+q*(A-8*m*N)),?_⟩
  rw [mul_pow,h,pow_add]
  ring
end

/-- 8 is the unique real constant eliminating the linear drift. -/
theorem unique_drift (c B : ℝ) (a : ℕ → ℝ)
    (first : ∀ m : ℕ, |a m - 8*m| ≤ B)
    (other : ∀ m : ℕ, |a m - c*m| ≤ B) : c=8 := by
  by_contra h
  have p : 0 < |c-8| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*B/|c-8|)
  have q := (div_lt_iff p).mp hn
  have t : |(c-8)*n| ≤ B+B := by
    rw [show (c-8)*(n:ℝ)=(a n-8*n)-(a n-c*n) by ring]
    exact (abs_sub _ _).trans (add_le_add (first n) (other n))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at t
  linarith only [t,q]

#print axioms sparse
#print axioms diagonal_index
#print axioms positive_power
#print axioms linear_power
#print axioms absorb
#print axioms unique_drift
end Shell184
