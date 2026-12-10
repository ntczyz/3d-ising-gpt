import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace StarOrbit142

def occupied : List Bool → ℕ
  | [] => 0
  | false :: s => occupied s
  | true :: s => occupied s + 1

def vacant : List Bool → ℕ
  | [] => 0
  | false :: s => vacant s + 1
  | true :: s => vacant s

theorem counts (s : List Bool) : occupied s + vacant s = s.length := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp only [occupied, vacant, List.length_cons] <;> omega

variable {R : Type*} [CommSemiring R]

/-- Enumerate all output leaf subsets.  Flipping a leaf selects its unique
transverse edge, with activity t. -/
def raw (t : R) : List Bool → (List Bool → R) → R
  | [], f => f []
  | false :: s, f => raw t s (fun v => f (false :: v)) +
      t * raw t s (fun v => f (true :: v))
  | true :: s, f => t * raw t s (fun v => f (false :: v)) +
      raw t s (fun v => f (true :: v))

theorem raw_congr (t : R) (s : List Bool) (f g : List Bool → R)
    (h : ∀ v, v.length = s.length → f v = g v) : raw t s f = raw t s g := by
  induction s generalizing f g with
  | nil => exact h [] rfl
  | cons b s ih =>
    have same (c : Bool) : raw t s (fun v => f (c::v)) =
        raw t s (fun v => g (c::v)) :=
      ih _ _ (fun v hv => h _ (by simpa using hv))
    cases b <;> simp only [raw, same]

def off (t : R) (g : ℕ → R) (j : ℕ) := g j + t*g (j+1)
def onBit (t : R) (g : ℕ → R) (j : ℕ) := t*g j + g (j+1)

theorem commute_bits (t : R) (g : ℕ → R) :
    off t (onBit t g) = onBit t (off t g) := by
  funext j
  simp only [off, onBit]
  ring

def zeros (t : R) : ℕ → (ℕ → R) → ℕ → R
  | 0, g => g
  | n+1, g => off t (zeros t n g)

def regroup (t : R) : ℕ → ℕ → (ℕ → R) → ℕ → R
  | 0, z, g => zeros t z g
  | n+1, z, g => onBit t (regroup t n z g)

theorem extra_zero (t : R) (i z : ℕ) (g : ℕ → R) :
    regroup t i (z+1) g = off t (regroup t i z g) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [regroup, ih, commute_bits]

theorem grouped_raw (t : R) (s : List Bool) (g : ℕ → R) (j : ℕ) :
    raw t s (fun v => g (j+occupied v)) =
      regroup t (occupied s) (vacant s) g j := by
  induction s generalizing j with
  | nil => simp [occupied, vacant, raw, regroup, zeros]
  | cons b s ih =>
    have shift (v : List Bool) : j + (occupied v + 1) = j+1+occupied v := by omega
    cases b <;> simp only [raw, occupied, vacant, shift, ih, extra_zero, regroup, off, onBit]

def vertical (u : R) (i : ℕ) := u^((i+1)/2)

def step (t u : R) (f : List Bool → R) (s : List Bool) :=
  vertical u (occupied s) * raw t s f

def small (t u : R) (m : ℕ) (g : ℕ → R) (i : ℕ) :=
  vertical u i * regroup t i (m-i) g 0

theorem all_layers (t u : R) (m n : ℕ) (f : List Bool → R) (g : ℕ → R)
    (initial : ∀ s : List Bool, s.length=m → f s = g (occupied s))
    (s : List Bool) (hs : s.length=m) :
    ((step t u)^[n] f) s = ((small t u m)^[n] g) (occupied s) := by
  induction n generalizing s with
  | zero => exact initial s hs
  | succ n ih =>
    simp only [Function.iterate_succ_apply', step, small]
    congr 1
    let a := (small t u m)^[n] g
    have h := raw_congr t s ((step t u)^[n] f) (fun v => a (0+occupied v))
      (fun v hv => by simpa [a] using ih v (hv.trans hs))
    rw [h, grouped_raw]
    have hcount := counts s
    have : vacant s = m - occupied s := by omega
    rw [this]

theorem zeros_moment (t q : R) (z j : ℕ) :
    zeros t z (fun k => q^k) j = (1+t*q)^z * q^j := by
  induction z generalizing j with
  | zero => simp [zeros]
  | succ z ih =>
    simp only [zeros, off, ih, pow_succ]
    ring

theorem all_moments (t q : R) (i z j : ℕ) :
    regroup t i z (fun k => q^k) j =
      (t+q)^i * (1+t*q)^z * q^j := by
  induction i generalizing j with
  | zero => simp [regroup, zeros_moment]
  | succ i ih =>
    simp only [regroup, onBit, ih, pow_succ]
    ring

/-- q may be a polynomial indeterminate, so each output population has
its full transverse polynomial, simultaneously. -/
theorem row_polynomial (t q : R) (s : List Bool) :
    raw t s (fun v => q^(occupied v)) =
      (t+q)^(occupied s) * (1+t*q)^(vacant s) := by
  simpa using (grouped_raw t s (fun k => q^k) 0).trans
    (all_moments t q (occupied s) (vacant s) 0)

#print axioms counts
#print axioms grouped_raw
#print axioms all_layers
#print axioms row_polynomial

section Support
variable {S : Type*} [CommRing S]

def toggle (b : Bool) (n : ℕ) : S := if b || (n == 0) then 1 else 0

def exactThree (f : Bool → Bool → Bool → S) : S :=
  f true true true - f true true false - f true false true - f false true true
  + f true false false + f false true false + f false false true - f false false false

/-- On every monomial of a pressure series the eight physical edge toggles
select exactly the monomials using all three edges. -/
theorem extract_monomial (a b d : ℕ) (c : S) :
    exactThree (fun x y z => c * toggle x a * toggle y b * toggle z d) =
      if a = 0 ∨ b = 0 ∨ d = 0 then 0 else c := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> by_cases hd : d=0 <;>
    simp [exactThree,toggle,ha,hb,hd]

def bitSize : Bool → ℕ
  | false => 0
  | true => 1

theorem compressed_support (p : ℕ → S) :
    exactThree (fun x y z => p (bitSize x + bitSize y + bitSize z)) =
      p 3-3*p 2+3*p 1-p 0 := by
  simp only [exactThree,bitSize]
  norm_num
  ring

#print axioms extract_monomial
#print axioms compressed_support
end Support

section ThreeArms
variable {S : Type*} [CommRing S]

/-- The actual three-leaf orbit matrix, subtracted from a scalar diagonal. -/
def pencil (z t u : S) : Matrix (Fin 4) (Fin 4) S :=
  !![z-1, -3*t, -3*t^2, -t^3;
     -u*t, z-u*(1+2*t^2), -u*(2*t+t^3), -u*t^2;
     -u*t^2, -u*(2*t+t^3), z-u*(1+2*t^2), -u*t;
     -u^2*t^3, -3*u^2*t^2, -3*u^2*t, z-u^2]

private def minorThree (a b c d e f g h i : S) : S :=
  a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3000000 in
theorem physical_quartic (z t u : S) :
    (pencil z t u).det =
      z^4 - (u^2+1+u*(2+4*t^2))*z^3
      + (u*(1+u^2)*(2+t^2-3*t^4)+2*u^2*(1-t^6))*z^2
      - u^2*(1-t^2)^3*(u^2+1+u*(2+4*t^2))*z + u^4*(1-t^2)^6 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  change (-1:S)^0 * (z-1) * minorThree
      (z-u*(1+2*t^2)) (-u*(2*t+t^3)) (-u*t^2)
      (-u*(2*t+t^3)) (z-u*(1+2*t^2)) (-u*t)
      (-3*u^2*t^2) (-3*u^2*t) (z-u^2)
    + (-1:S)^1 * (-3*t) * minorThree
      (-u*t) (-u*(2*t+t^3)) (-u*t^2)
      (-u*t^2) (z-u*(1+2*t^2)) (-u*t)
      (-u^2*t^3) (-3*u^2*t) (z-u^2)
    + (-1:S)^2 * (-3*t^2) * minorThree
      (-u*t) (z-u*(1+2*t^2)) (-u*t^2)
      (-u*t^2) (-u*(2*t+t^3)) (-u*t)
      (-u^2*t^3) (-3*u^2*t^2) (z-u^2)
    + (-1:S)^3 * (-t^3) * minorThree
      (-u*t) (z-u*(1+2*t^2)) (-u*(2*t+t^3))
      (-u*t^2) (-u*(2*t+t^3)) (z-u*(1+2*t^2))
      (-u^2*t^3) (-3*u^2*t^2) (-3*u^2*t) = _
  unfold minorThree
  ring

theorem quadratic_pair (z a b c : S) :
    (z^2-a*z+c)*(z^2-b*z+c) =
    z^4-(a+b)*z^3+(a*b+2*c)*z^2-c*(a+b)*z+c^2 := by ring

theorem collision_discriminant (x r : S) (hr : r^2=1-x+x^2) :
    (2*x-2*r)^2-4*(1-x)^3=4*x*(1-r)^2 := by
  calc
    _ = 4*x*(1-r)^2+4*(1-x)*(r^2-(1-x+x^2)) := by ring
    _ = _ := by rw [hr]; ring

theorem collision_sixth (x r : S) (hr : r^2=1-x+x^2) :
    (1+r)^2*((2*x-2*r)^2-4*(1-x)^3)=4*x^3*(1-x)^2 := by
  rw [collision_discriminant x r hr]
  calc
    _ = 4*x*(1-r^2)^2 := by ring
    _ = _ := by rw [hr]; ring

#print axioms physical_quartic
#print axioms quadratic_pair
#print axioms collision_sixth
end ThreeArms

end StarOrbit142
