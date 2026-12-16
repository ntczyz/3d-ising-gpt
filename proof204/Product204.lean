import Single204

namespace Rim204
open PowerSeries Finset
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] {z u : Rows F}

/-- A normalized partition function minus one has no constant or linear
    term and is bounded by the quadratic envelope. -/
structure Good (z : Rows F) : Prop where
  degree : quadratic z
  start : ∀ i < 2, coeff _ i z = 0

lemma degree_sum {I : Type*} (s : Finset I) (p : I → Polynomial F) (D : ℕ)
    (h : ∀ i ∈ s, 4*(p i).natDegree ≤ D) :
    4*(∑ i ∈ s, p i).natDegree ≤ D := by
  rw [Nat.mul_comm,←Nat.le_div_iff_mul_le (by decide : 0<4)]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  rw [Nat.le_div_iff_mul_le (by decide : 0<4),Nat.mul_comm]
  exact h i hi

theorem double_gap (hz : Good z) (hu : Good u) (n : ℕ) :
    4*(coeff _ n (z*u)).natDegree ≤ n*(n-2) := by
  rw [coeff_mul]
  apply degree_sum
  rintro ⟨i,j⟩ hij
  rw [mem_antidiagonal] at hij
  change i+j = n at hij
  dsimp only
  by_cases a : i < 2
  · simp [hz.start i a]
  by_cases b : j < 2
  · simp [hu.start j b]
  refine le_trans (Nat.mul_le_mul_left _ Polynomial.natDegree_mul_le) ?_
  rw [Nat.mul_add]
  apply le_trans (Nat.add_le_add (hz.degree i) (hu.degree j))
  have ai : i ≤ n-2 := by omega
  have bj : j ≤ n-2 := by omega
  rw [sq,sq]
  exact (Nat.add_le_add (Nat.mul_le_mul_left i ai) (Nat.mul_le_mul_left j bj)).trans
    (by rw [← Nat.add_mul,hij])

theorem good_mul (hz : Good z) (hu : Good u) : Good (z*u) where
  degree := by
    intro n
    rw [sq]
    exact (double_gap hz hu n).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  start := by
    intro n hn
    rw [coeff_mul]
    apply sum_eq_zero
    intro a ha
    rw [mem_antidiagonal] at ha
    rw [hz.start a.1 (by omega),zero_mul]

lemma good_pow (hz : Good z) (t : ℕ) : Good (z^(t+1)) := by
  induction t with
  | zero => simpa using hz
  | succ t ht =>
    rw [pow_succ]
    exact good_mul ht hz

/-- All products with two or more factors are invisible in the band. -/
theorem pow_off_rim (hz : Good z) (r k t : ℕ) (hk : k < r) :
    (coeff _ (2*r) (z^(t+2))).coeff (r^2-k) = 0 := by
  rw [pow_succ]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have s := double_gap (good_pow hz t) hz (2*r)
  rw [Nat.mul_comm (2*r) (2*r-2)] at s
  exact by have := s.trans_lt (deficit_gap hk); omega

/-- For any fixed V-degree m only finitely many terms of the logarithm
    are needed. The first omitted power has order above m. -/
theorem high_power_off (hz : Good z) (n m : ℕ) (h : m < n) :
    coeff _ m (z^n) = 0 := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rw [pow_succ,coeff_mul]
    apply sum_eq_zero
    intro a ha
    rw [mem_antidiagonal] at ha
    by_cases small : a.2 < 2
    · rw [hz.start a.2 small,mul_zero]
    · rw [ih a.1 (by omega),zero_mul]

#print axioms double_gap
#print axioms good_mul
#print axioms pow_off_rim
#print axioms high_power_off
end
end Rim204
