import Decimate93

namespace Shell93

-- Extremes of both shells can be matched only at distance at most one.
theorem extremes (d r s : ℤ)
    (a : |d+r-s|≤1) (b : |d-r+s|≤1) : |d|+|r-s|≤1 := by
  rw [abs_le] at a b
  rcases le_total 0 d with hd|hd <;>
    rcases le_total 0 (r-s) with hs|hs <;>
    simp_all only [abs_of_nonneg,abs_of_nonpos] <;> omega

theorem no_crossed_match (r centerShift gap : ℕ) (hr : 4≤r)
    (hc : centerShift≤3) (hg : 2*r≤gap+centerShift) : 1<gap := by omega

-- Translating each shell site by +e_x leaves exactly one in the l1 ball
-- of radius r-1. Its path of length r-1 is a straight path.
theorem shell_overlap (r : ℤ) (hr : 0<r) :
    abs (1-r)=r-1 ∧ abs (1+r)>r-1 ∧ abs (1:ℤ)+abs r>r-1 ∧ abs (1:ℤ)+abs (-r)>r-1 := by
  rw [abs_of_nonpos (show 1-r≤0 by omega),abs_of_pos (show 0<1+r by omega),
      abs_neg,abs_of_pos hr,abs_of_pos (show (0:ℤ)<1 by decide)]
  omega

-- The sixth Newton power sum forces a root close to the origin.
-- u denotes reciprocal roots with multiplicity.
theorem sixth_bound {I : Type*} [Fintype I] (u : I → ℂ) (count M : ℝ)
    (powerSum : (∑ i, (u i)^6)=((6*count:ℝ):ℂ))
    (bound : ∀ i, ‖u i‖^6≤M) :
    6*count ≤ Fintype.card I*M := by
  calc
    6*count ≤ |6*count| := le_abs_self _
    _ = ‖∑ i, (u i)^6‖ := by rw [powerSum,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ∑ i, ‖(u i)^6‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum fun i _ => by simpa using bound i
    _ = Fintype.card I*M := by simp

end Shell93
