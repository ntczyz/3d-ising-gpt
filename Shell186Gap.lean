import Speed178Map
namespace Shell186
noncomputable section

def vPlus (m : ℝ) := (2*m^3 + 9*m^2 + 13*m)/3
def vMinus (m : ℝ) := (2*(m-3)^3 + 3*(m-3)^2 + (m-3))/3

theorem cone16 (m : ℝ) :
    vMinus m - vPlus (m-7) = 6*m^2 - 48*m + 102 := by
  unfold vPlus vMinus
  ring

theorem loss (K l c e : ℝ) (a : K ≤ 1/10) (b : l ≤ 7/10)
    (d : c ≤ 1/5) (f : e ≤ 2) :
    20*K + 4*c + 12*l + 2*(4*K + e) ≤ 16 := by linarith

theorem gap16 (s m : ℝ) (hs : 2 ≤ s) (hm : 64 ≤ m) :
    2*s*vPlus (m-7) + 4*m^2 ≤ 2*s*vMinus m - 16*m^2 := by
  have d : 5*m^2 ≤ vMinus m - vPlus (m-7) := by
    rw [cone16]
    nlinarith
  have h := mul_le_mul_of_nonneg_left d (show 0 ≤ 2*s by linarith)
  linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg m)]

theorem left_ratio (n : ℕ) (k : ℕ) (hk : 1 ≤ k) (h : 16*k ≤ n) :
    n+1-16*k ≤ 2*((n+1)/2-7) := by omega

#print axioms cone16
#print axioms loss
#print axioms gap16
#print axioms left_ratio
end
end Shell186
