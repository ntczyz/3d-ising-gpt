import Historical59

namespace Shell60

-- After cancelling the common row power, even the cold endpoint is regular.
theorem clear_row (q a b : ℝ) (e d : ℕ) :
    q ^ d * a + q ^ e * b =
    q ^ min e d * (q ^ (d - min e d) * a + q ^ (e - min e d) * b) := by
  have hd : min e d + (d - min e d) = d := by omega
  have he : min e d + (e - min e d) = e := by omega
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hd, he]

def response (e d : ℕ) : ℚ := if e < d then 0 else if e = d then 1/2 else 1

theorem endpoint (e d : ℕ) :
    ((0 : ℚ) ^ (d - min e d) + 0 ^ (e - min e d)) * response e d =
    0 ^ (d - min e d) := by
  rcases lt_trichotomy e d with h | h | h
  · have hn : d - e ≠ 0 := by omega
    simp [response, h, min_eq_left (Nat.le_of_lt h), zero_pow hn]
  · subst d
    norm_num [response]
  · have hn : e - d ≠ 0 := by omega
    simp [response, Nat.not_lt_of_ge (Nat.le_of_lt h), Ne.symm (Nat.ne_of_lt h),
      min_eq_right (Nat.le_of_lt h), zero_pow hn]

-- Twice the shell response row: sums below the diagonal and a unit pivot.
theorem independent (n : ℕ) (c : ℕ → ℚ)
    (hz : ∀ i < n, 2 * (Finset.range i).sum c + c i = 0) :
    ∀ i < n, c i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have lower : (Finset.range i).sum c = 0 := Finset.sum_eq_zero
      (fun j hj => ih j (Finset.mem_range.mp hj) (lt_trans (Finset.mem_range.mp hj) hi))
    simpa [lower] using hz i hi

end Shell60

namespace Shell60

-- k isolated-from-each-other flips: each contributes its full local degree.
theorem distinct_walls (deg : ℕ → ℕ) (h : ∀ k, 0 < deg k) :
    StrictMono (fun k => (Finset.range k).sum deg) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [Finset.sum_range_succ]
  exact Nat.lt_add_of_pos_right (h k)

end Shell60
