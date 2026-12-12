import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Algebraic checks for the scalar inverse-cone recurrence obstruction.
    The discrete index is m. P denotes the polynomial in the residual
    ratio x=(-1/2)^(m-2), independent of the temperature argument. -/
namespace Tropical149Barrier

def stamp (m : ℤ) := 2*m^3-3*m^2-5*m+15

theorem third (m : ℤ) :
    stamp (m+3) - 3*stamp (m+2) + 3*stamp (m+1) - stamp m = 12 := by
  unfold stamp
  ring

-- Differences of monomial exponents. Equal cubic, quadratic and
-- linear coefficients in m force all three moment sums to vanish.
theorem leading_kernel (a b c d e : ℤ)
    (cubic : 2*a + 2*b + 2*c + 2*d + 2*e = 0)
    (quad : -3*a + 3*b + 9*c + 15*d + 21*e = 0)
    (lin : -5*a - 5*b + 7*c + 31*d + 67*e = 0) :
    ∃ i j : ℤ, a = -i ∧ b = 3*i-j ∧ c = -3*i+3*j ∧ d = i-3*j ∧ e = j := by
  refine ⟨-a,e,?_⟩
  omega

theorem aligned (m i j : ℤ) :
    -i*stamp m+(3*i-j)*stamp (m+1)+(-3*i+3*j)*stamp (m+2)+
      (i-3*j)*stamp (m+3)+j*stamp (m+4) = 12*(i+j) := by
  unfold stamp
  ring

theorem four_injective (i j : ℤ) (last : j=0) (first : -i=0) :
    i=0 ∧ j=0 := by omega

theorem leading_power (n : ℤ) :
    let f := fun k : ℤ => (k+1)^2+1+4*k
    f (n+3) - 3*f (n+2) + 3*f (n+1) - f n = 0 := by
  dsimp only
  ring

def P (x : ℤ) := (140+14*x-x^2)*(28-2*x+x^2)
theorem expand (x : ℤ) :
    P x = 3920+112*x+84*x^2+16*x^3-x^4 := by
  unfold P
  ring

-- P_j(X)=16^j P((-1/2)^j X), a version with integral coefficients.
def pj (j : ℕ) (x : ℤ) :=
  3920*16^j + 112*(-8)^j*x + 84*4^j*x^2 + 16*(-2)^j*x^3-x^4

def num (x : ℤ) := pj 3 x * (pj 1 x)^3
def den (x : ℤ) := (pj 2 x)^3 * pj 0 x

theorem nonconstant :
    num 0 = den 0 ∧ num 0 ≠ 0 ∧ den 1 ≠ 0 ∧ num 1 ≠ den 1 := by
  norm_num [num,den,pj]

-- A monomial at position (i,j) has the exponents below. The following
-- five offsets are witnessed by vertices on the primitive resultant.
def exps (i j : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (16-i,3*i-j,12-3*i+3*j,32+i-3*j,j)
theorem homogeneous (i j : ℤ) :
    let e := exps i j
    e.1 + e.2.1 + e.2.2.1 + e.2.2.2.1 + e.2.2.2.2 = 60 := by
  dsimp only [exps]
  ring

theorem minimum_total (a b c d e i j : ℤ)
    (h₀ : 0 ≤ a-i-16) (h₁ : 0 ≤ b+3*i-j)
    (h₂ : 0 ≤ c-3*i+3*j-12) (h₃ : 0 ≤ d+i-3*j-32)
    (h₄ : 0 ≤ e+j) : 60 ≤ a+b+c+d+e := by omega

theorem temperature_width (base u v : ℤ)
    (h : u ≤ base) (g : base + 4*(16+16) ≤ v) : 128 ≤ v-u := by omega

-- In the formal-series obstruction n is a record for the cubic-subtracted
-- logarithm. k is the loss in the largest index of a convolution term.
theorem close_record (n k extra : ℝ) (nk : 2*k ≤ n)
    (k0 : 0 ≤ k) (ex : 10*extra ≤ n^2*k) :
    (n^3-(n-k)^3)/2 - (5/4)*(k^3+extra) ≥ n^2*k/4 := by
  have n0 : 0 ≤ n := by linarith
  have h1 := mul_le_mul_of_nonneg_right nk (mul_nonneg n0 k0)
  have h2 := mul_le_mul_of_nonneg_right nk (sq_nonneg k)
  linarith only [h1,h2,ex,mul_nonneg (sq_nonneg n) k0]

theorem far_record (n d : ℝ) (nd : 4*d ≤ n) (n0 : 0 ≤ n) :
    (3/4)*n^3-(5/4)*(n/2)^2*(n+d) ≥ n^3/4 := by
  have x := mul_le_mul_of_nonneg_right nd (sq_nonneg n)
  linarith only [x,mul_nonneg (sq_nonneg n) n0]

#print axioms third
#print axioms leading_kernel
#print axioms aligned
#print axioms leading_power
#print axioms nonconstant
#print axioms homogeneous
#print axioms minimum_total
#print axioms temperature_width
#print axioms close_record
#print axioms far_record
end Tropical149Barrier
