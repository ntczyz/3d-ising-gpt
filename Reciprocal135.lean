import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Reciprocal135

variable {F : Type*} [Field F]

def invCoord (x : F) := x / (1-x)^2
def oddCoord (x : F) := (1+x)/(1-x)

theorem invCoord_invert {x : F} (hx : x ≠ 0) (h1 : 1-x ≠ 0) :
    invCoord x⁻¹ = invCoord x := by
  have h : 1-x⁻¹ ≠ 0 := by
    intro e
    apply h1
    have e' := congrArg (fun t : F => t*x) e
    have he : x - 1 = 0 := by simpa [sub_mul, hx] using e'
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm
  unfold invCoord
  apply (div_eq_div_iff (pow_ne_zero _ h) (pow_ne_zero _ h1)).2
  field_simp [hx]
  ring

theorem oddCoord_invert {x : F} (hx : x ≠ 0) (h1 : 1-x ≠ 0) :
    oddCoord x⁻¹ = -oddCoord x := by
  have h : 1-x⁻¹ ≠ 0 := by
    intro e
    apply h1
    have e' := congrArg (fun t : F => t*x) e
    have he : x - 1 = 0 := by simpa [sub_mul, hx] using e'
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm
  unfold oddCoord
  rw [← neg_div]
  apply (div_eq_div_iff h h1).2
  field_simp [hx]
  ring

variable {R : Type*} [CommRing R]
def spread (x y z : R) := (x-y)^2+(y-z)^2+(z-x)^2
def six (p q r : R × R × R) :=
  p.1*q.2.1*r.2.2 + p.1*r.2.1*q.2.2 +
  q.1*p.2.1*r.2.2 + q.1*r.2.1*p.2.2 +
  r.1*q.2.1*p.2.2 + r.1*p.2.1*q.2.2

theorem spread_diag (x : R) : spread x x x = 0 := by simp [spread]
theorem spread_swap (x y z : R) : spread y x z = spread x y z := by unfold spread; ring
theorem spread_cycle (x y z : R) : spread y z x = spread x y z := by unfold spread; ring
theorem spread_diagonal_shift (x t i j k : R) :
    spread (x+t*i) (x+t*j) (x+t*k) = t^2 * spread i j k := by unfold spread; ring
theorem six_swap (p q r : R × R × R) : six q p r = six p q r := by unfold six; ring
theorem six_cycle (p q r : R × R × R) : six q r p = six p q r := by unfold six; ring
theorem six_flip (a b c : R) (q r : R × R × R) :
    six (-a,-b,-c) q r = -six (a,b,c) q r := by unfold six; dsimp; ring

/-- r=n+1. For the equal transverse activities set b=A(u), j=C_r(u), d=C(u).
    The explicit b^(2n+1) is the first possible order in u. -/
theorem equal_transverse (n : ℕ) (a b h j c d : R) :
    spread a b b *
      six (h*a^(n+1), c*a^n, c*a^(n+1))
        (j*b^(n+1), d*b^n, d*b^(n+1)) (j*b^(n+1), d*b^n, d*b^(n+1)) =
    b^(2*n+1) * (4*(a-b)^2 *
      (h*a^(n+1)*d^2 + j*c*d*(a^n*b+a^(n+1)))) := by
  simp only [spread,six,show 2*n+1=n+n+1 by omega,pow_succ,pow_add]
  ring

/-- After dividing by u^(2r-1) and setting u=0, A(u)/u, C(u) and C_r(u)
    specialize to 1. -/
theorem at_transverse_zero (n : ℕ) (a h c : R) :
    4*(a-0)^2*(h*a^(n+1)*(1:R)^2 + 1*c*1*(a^n*0+a^(n+1))) =
      4*a^(n+3)*(h+c) := by simp only [pow_succ]; ring

theorem denominator_cleared (n : ℕ) (a s c : F) (hs : 1-s ≠ 0) :
    (1-s)*(4*a^(n+3)*(oddCoord s+c)) =
      4*a^(n+3)*((1+s)+(1-s)*c) := by
  have cancel : (1-s)*((1+s)/(1-s))=1+s := by field_simp [hs]
  calc
    _ = 4*a^(n+3)*((1-s)*((1+s)/(1-s))+(1-s)*c) := by unfold oddCoord; ring
    _ = _ := by rw [cancel]

theorem at_first_pole (n : ℕ) (a c : R) :
    4*a^(n+3)*((1+(1:R))+(1-1)*c) = 8*a^(n+3) := by ring

/-- A list of (activity degree, pole order) for the internal factors of
    the resonant Neumann series. Each factor is preceded by a simple pole. -/
theorem internal_poles (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, p.2 + 1 ≤ p.1) :
    (l.map Prod.snd).sum + l.length ≤ (l.map Prod.fst).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (by simp)
    have ht := ih (fun u hu => h u (by simp [hu]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem schur_poles (l : List (ℕ × ℕ)) (m i j n : ℕ) (hm : 1 ≤ m)
    (h : ∀ p ∈ l, p.2 + 1 ≤ p.1) (hi : m ≤ i) (hj : m ≤ j)
    (degree : i+j+(l.map Prod.fst).sum ≤ n) :
    (l.map Prod.snd).sum + l.length + 1 ≤ n - (2*m-1) := by
  have ht := internal_poles l h
  omega

/-- Passing to the formal logarithm or a product preserves the sharpened bound. -/
theorem log_poles (l : List ℕ) (b : ℕ) :
    (l.map (fun n => n-b)).sum ≤ l.sum-b := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

theorem half_unique (P Q : ℕ → R) (d : ℕ) (s : R)
    (hP : ∀ i ≤ d, P (d-i) = s * P i) (hQ : ∀ i ≤ d, Q (d-i) = s * Q i)
    (lo : ∀ i ≤ d/2, P i = Q i) (i : ℕ) (hi : i ≤ d) : P i = Q i := by
  by_cases ht : i ≤ d/2
  · exact lo i ht
  · have hj : d-i ≤ d/2 := by omega
    have hh : d-(d-i)=i := by omega
    have h0 := hP (d-i) (by omega)
    have h1 := hQ (d-i) (by omega)
    simpa [hh, lo _ hj] using h0.trans ((congrArg (fun t => s*t) (lo _ hj)).trans h1.symm)

theorem signed_digit_unique {B a b : ℤ} (eqv : Int.ModEq B a b)
    (al : -B < 2*a) (ah : 2*a < B) (bl : -B < 2*b) (bh : 2*b < B) : a=b := by
  have small : |b-a| < B := abs_lt.mpr ⟨by omega, by omega⟩
  have he := Int.eq_zero_of_abs_lt_dvd eqv.dvd small
  omega

/-- Cauchy bound for the signed, fourteen-times-log coefficients, including
    the four section contributions, through longitudinal power 20. -/
theorem seven_digit_budget : 4*14*2^20*(8*31)^14 < (2^143 : ℕ) := by norm_num

/-- The two all-odd trees use h₁,h₂ horizontal edges. Every trivalent vertex
    needs a horizontal edge incidence, of which each horizontal edge supplies two. -/
theorem angular_selection (r j h₁ h₂ : ℕ) (a : r-1 ≤ 2*h₁) (b : r-1 ≤ 2*h₂)
    (grade : h₁+h₂=2*j) : r-1 ≤ 2*j := by omega

/-- A connected simple support has at least as many edges as the number of
    odd vertices minus one. Deleting h horizontal edges leaves at most h+1
    vertical paths. Restoring one edge changes at most two parity marks. -/
theorem endpoint_excess (r h d support : ℕ)
    (tree : 2*r-1 ≤ support) (total : support ≤ d)
    (parity : 2*r ≤ 2*(h+1)+2*h+2*(d-support)) :
    2*r-1+(r-1-2*h) ≤ d := by omega

theorem angular_schur_poles (r j hb hc i k n : ℕ) (hr : 1 ≤ r)
    (l : List (ℕ × ℕ)) (h : ∀ p ∈ l, p.2 + 1 ≤ p.1)
    (horizontal : hb+hc ≤ 2*j)
    (left : 2*r-1+(r-1-2*hb) ≤ i) (right : 2*r-1+(r-1-2*hc) ≤ k)
    (grade : i+k+(l.map Prod.fst).sum ≤ n) :
    (l.map Prod.snd).sum+l.length+1 ≤ n-(4*r-3+2*(r-1-2*j)) := by
  have ht := internal_poles l h
  omega

theorem evaluated_row_unique (p : Polynomial ℚ) (points : Finset ℚ)
    (degree : p.natDegree ≤ 234) (count : 236 ≤ points.card)
    (vanishes : ∀ x ∈ points, p.eval x = 0) : p=0 :=
  Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p points vanishes (by omega)

#print axioms invCoord_invert
#print axioms oddCoord_invert
#print axioms spread_diagonal_shift
#print axioms six_flip
#print axioms equal_transverse
#print axioms at_transverse_zero
#print axioms denominator_cleared
#print axioms at_first_pole
#print axioms schur_poles
#print axioms log_poles
#print axioms half_unique
#print axioms signed_digit_unique
#print axioms seven_digit_budget
#print axioms angular_selection
#print axioms endpoint_excess
#print axioms angular_schur_poles
#print axioms evaluated_row_unique
end Reciprocal135
