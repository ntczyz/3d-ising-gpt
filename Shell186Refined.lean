import Speed178Map

namespace Temp186
noncomputable section

def vec (m : ℝ) := m*(m+1)*(2*m+1)/3-2*m^2-2*m+5
def pole (A j : ℝ) := ((j-1)^3-A*(j-1)+48)/6

theorem pair_even (m : ℝ) : 2*vec m = pole 13 (2*m) := by
  unfold vec pole
  ring

theorem pair_odd (m : ℝ) : vec m + vec (m+1) = pole 10 (2*m+1) := by
  unfold vec pole
  ring

theorem mask (s t : ℝ) (h : s^2=1) (p : 0<t) : 0 < s*t*s := by
  rwa [mul_right_comm,← sq,h,one_mul]

theorem common (n : ℝ) :
    pole 10 (2*n-1) - 8*pole 13 n = 14*n - 70 ∧
    pole 10 (2*n-1) - 8*pole 10 n = 10*n - 66 := by
  unfold pole
  constructor <;> ring

theorem split (n : ℝ) (big : 8 ≤ n) :
    0 < pole 10 (2*n-1) - 8*pole 13 n ∧ 0 < pole 10 (2*n-1) - 8*pole 10 n := by
  rw [(common n).1,(common n).2]
  constructor <;> linarith

theorem shift (A B s n k : ℝ) :
    pole A (2*n-s) - 8*pole B (n+k) =
    (2-2*s-4*k)*n^2 + ((1+s)^2 - 4*(k-1)^2 + (4*B-A)/3)*n +
      pole A (-s)-8*pole B k := by
  unfold pole
  ring

theorem scale (A d e s n k : ℝ) (hd : d ≠ 0) :
    6*e*pole A (d*(n-k)-s) =
      (e*d^3)*(n-(k+(s+1)/d))^3 -
      (e*d^3)*A/d^2*(n-(k+(s+1)/d)) + 48*e := by
  unfold pole
  field_simp
  ring

theorem mixed (n k : ℝ) (hk : 0 ≤ k) (h : 2*k ≤ n) :
    (n-k)^3+k^3 ≤ n^3-3/2*n^2*k := by
  have p := mul_nonneg (mul_nonneg (show 0 ≤ n by linarith) hk)
    (show 0 ≤ n-2*k by linarith)
  linarith only [p]

theorem low (n y : ℝ) (h : 2*y ≤ n) (p : 0 ≤ y) : y^3 ≤ n^2/4*y := by
  have s := pow_le_pow_left (by linarith) h 2
  linarith only [mul_le_mul_of_nonneg_right s p]

def slope (m : ℝ) := 2*m^2-2
def cost (m : ℝ) := (2*m)*slope m - 2*vec m
def lineAt (m n : ℝ) := n*slope m - cost m

theorem supporting (m n : ℝ) :
    lineAt (m+1) n - lineAt m n = (4*m+2)*(n-2*m-2) := by
  unfold lineAt cost slope vec
  ring

theorem matches_poles (m : ℝ) :
    lineAt m (2*m) = pole 13 (2*m) ∧
    lineAt m (2*m+1) = pole 10 (2*m+1) := by
  unfold lineAt cost slope vec pole
  constructor <;> ring

#print axioms pair_even
#print axioms pair_odd
#print axioms mask
#print axioms common
#print axioms split
#print axioms shift
#print axioms scale
#print axioms mixed
#print axioms low
#print axioms supporting
#print axioms matches_poles
end
end Temp186
