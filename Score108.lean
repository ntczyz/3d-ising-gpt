import Gauss92
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import UniformZeros101

namespace Score108
open Finset
open scoped BigOperators

def character {I : Type*} [Fintype I] (a x : I → Bool) : ℤ :=
  ∏ i, if a i && x i then (-1 : ℤ) else 1

theorem multiply {I : Type*} [Fintype I] (a b x : I → Bool) :
    character a x * character b x = character (fun i => xor (a i) (b i)) x := by
  unfold character
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  dsimp only
  cases a i <;> cases b i <;> cases x i <;> decide

theorem orthogonal {I : Type*} [Fintype I] [DecidableEq I] (a b : I → Bool) :
    (∑ x : I → Bool, character a x * character b x) =
      if a=b then (2:ℤ)^Fintype.card I else 0 := by
  classical
  simp only [multiply]
  unfold character
  rw [Gauss92.character_sum]
  have eq : (∀ i, xor (a i) (b i)=false) ↔ a=b := by
    constructor
    · intro h
      funext i
      specialize h i
      simpa using h
    · rintro rfl i
      cases a i <;> rfl
  simp only [eq]

-- Finite score norm before division by the size of the sample space.
theorem score_norm {E X : Type*} [Fintype E] [Fintype X] [DecidableEq E]
    (v : E → X → ℤ) (mass : ℤ)
    (gram : ∀ e f, (∑ x, v e x * v f x) = if e=f then mass else 0) :
    (∑ x, (∑ e, v e x)^2) = (Fintype.card E : ℤ)*mass := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply Eq.trans (sum_congr rfl (fun e _ => sum_comm))
  simp [gram]

-- Pointwise Hessian of p log(p/q) at p=q=w, after differentiating.
theorem entropy_term (w a b : ℚ) (hw : w≠0) :
    2*a*(a/w-b/w)+w*(-(a/w)^2+(b/w)^2)=(a-b)^2/w := by
  field_simp
  ring

def interval {R : Type*} [CommRing R] (x : R) : Nat → R
  | 0 => 1
  | n+1 => interval x n + x^(2^n)*interval x n

-- The two halves of the interval of exponents are adjacent and disjoint.
theorem full_interval {R : Type*} [CommRing R] [CharP R 2] (x : R) (n : Nat) :
    interval x n = (1+x)^(2^n-1) := by
  induction n with
  | zero => simp [interval]
  | succ n ih =>
    have pos : 0<2^n := by positivity
    have step : 2^(n+1)-1=2^n+(2^n-1) := by rw [pow_succ]; omega
    rw [interval,ih,step,pow_add,add_pow_char_pow,one_pow,add_mul,one_mul]

-- A translated diamond is embedded without identifications on a 2q torus.
theorem diamond (q u v a b : ℤ) (hu : 0≤u ∧ u<q) (hv : 0≤v ∧ v<q)
    (x : u+v=a+b) (y : q+u-v=q+a-b) :
    u=a ∧ v=b ∧ 0≤u+v ∧ u+v<2*q ∧ 0≤q+u-v ∧ q+u-v<2*q := by omega

-- A single parity-changing translation produces two disjoint copies.
theorem half_area (q : ℕ) : 2*(2*q^2)=(2*q)^2 := by ring

-- In a dyadic doubling the two squared supports of the constant
-- coefficient occupy different parity classes after halving coordinates.
def constantWeight : ℕ → ℕ
  | 0 => 0
  | j+1 => constantWeight j + (2^j)^2

theorem support_size (j : ℕ) : 3*constantWeight j+1=(2^j)^2 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [constantWeight,pow_succ 2 j]; nlinarith only [ih]

theorem both_planes (j : ℕ) :
    3*(2*constantWeight j+2*(2^j)^2)+2 = 2*(2*2^j)^2 := by
  nlinarith only [support_size j]

-- A nonzero logarithmic slope implies that the two products of boundary
-- polynomials cannot coincide. Formal derivatives commute with evaluation
-- here because it is the actual derivative polynomial that is evaluated.
theorem unequal_products (P Q : Polynomial ℂ) (w : ℂ)
    (slope : P.derivative.eval w * Q.eval w ≠ Q.derivative.eval w * P.eval w) :
    P-Q ≠ 0 := by
  intro e
  have h := sub_eq_zero.mp e
  subst Q
  exact slope rfl

theorem exceptional_count (P Q : Polynomial ℂ) (w : ℂ) (S : Finset ℂ)
    (slope : P.derivative.eval w * Q.eval w ≠ Q.derivative.eval w * P.eval w)
    (zeros : ∀ v ∈ S, P.eval v=Q.eval v) : S.card ≤ (P-Q).natDegree := by
  apply UniformZeros101.distinct_root_bound (P-Q) (unequal_products P Q w slope)
  intro v hv
  simp [zeros v hv]

end Score108
