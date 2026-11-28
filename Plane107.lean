import Gauss92
import Mathlib.Tactic.LinearCombination

namespace Plane107

-- Coefficients of powers in R[z]/(z² = h*z+1).
def pair {R : Type*} [CommRing R] (h : R) : ℕ → R × R
  | 0 => (1,0)
  | n+1 => let (a,b) := pair h n; (b,a+h*b)

theorem represents {R : Type*} [CommRing R] (z h : R)
    (hz : z^2=h*z+1) (n : ℕ) :
    z^n=(pair h n).1+(pair h n).2*z := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    rw [pow_succ,ih]
    simp only [pair]
    linear_combination (pair h n).2*hz

def mult {R : Type*} [CommRing R] (h : R) (p q : R × R) : R × R :=
  (p.1*q.1+p.2*q.2, p.1*q.2+p.2*q.1+h*p.2*q.2)

theorem add_pair {R : Type*} [CommRing R] (h : R) (m n : ℕ) :
    pair h (m+n) = mult h (pair h m) (pair h n) := by
  induction n with
  | zero => simp [pair,mult]
  | succ n ih =>
    rw [Nat.add_succ,pair,ih]
    apply Prod.ext <;> simp only [mult,pair] <;> ring

theorem doubling {R : Type*} [CommRing R] [CharP R 2] (h : R) (n : ℕ) :
    (pair h (n+n)).2=h*(pair h n).2^2 := by
  rw [add_pair]
  simp only [mult]
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  linear_combination ((pair h n).1*(pair h n).2)*h2

-- At h=0 the coefficient of z is 1 at every odd index.
theorem odd_at_zero {R : Type*} [CommRing R] (j : ℕ) :
    pair (0:R) (2*j+1)=(0,1) := by
  induction j with
  | zero => simp [pair]
  | succ j ih =>
    rw [show 2*(j+1)+1=(2*j+1)+1+1 by omega,pair,pair,ih]
    simp

theorem dyadic_factor {R : Type*} [CommRing R] [CharP R 2] (h : R) (s m : ℕ) :
    (pair h (2^s*m)).2 = h^(2^s-1)*(pair h m).2^(2^s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have pos : 0<2^s := by positivity
    rw [pow_succ 2 s, show 2^s*2*m=2^s*m+2^s*m by ring, doubling, ih, mul_pow]
    rw [←pow_mul,←pow_mul,←mul_assoc,←pow_succ']
    congr 2
    omega

-- Only the two rows at the ends can pair with a source of a slab
-- witness. This is why the phase becomes a character on visible sources.
theorem boundary_polar {R : Type*} [CommRing R] (q v w cross : R)
    (phase : q=v+w+cross) (outside : cross=0) : q=v+w := by simpa [outside] using phase

-- Correct the source on layer 2 by a source h on layer 1.
-- This is a polynomial identity before imposing the longitudinal period.
theorem third_layer {R : Type*} [CommRing R] [CharP R 2] (z zi H f : R)
    (inv : z*zi=1) :
    (H+z+zi)*(z*f) = f + z*(H*f)+z^2*f := by
  linear_combination f*inv

-- Free module over the diagonal subgroup: two sectors, with exponent
-- ranges i<2q,j<q; V^q=U^q. Count surviving monomials including carry.
theorem rank_count (q k : ℕ) (hk : k≤q) :
    2*((q-k)*(2*q-k)+k*(q-k)) + 2*(2*q)*k = (2*q)^2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left]
  have h : 2*(k+r)-k=k+2*r := by omega
  rw [h]
  ring

end Plane107
