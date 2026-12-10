import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace BridgeJets143
section
variable {F : Type*} [CommRing F]

def cap0 (u : F) := 2*u*(u-2)*(u+1)
def cap1 (u : F) := 2*u*(u^2-2*u+4)*(1-u)
def cap2 (u : F) := 2*(3*u^2-5*u+1)*(1-u)^2
def cap3 (u : F) := 2*(3*u-2)*(1-u)^3
def cap4 (u : F) := 2*(1-u)^4
def farCap (u : F) := 4*u^2

/-- Numerator of the even/odd three-rail resolvent after extracting both leaves twice. -/
def capTop (u w : F) := -2*w*(u^4*w^3+u^3*w^4-6*u^3*w^3+3*u^3*w^2-2*u^3*w+
  3*u^2*w^3+3*u^2*w-2*u*w^3+3*u*w^2-6*u*w+u+w)

theorem cap_partial_fractions (u w : F) :
    (1-u)*capTop u w =
    -(farCap u*(1-w)^5+(1-u*w)*
      (cap0 u*(1-w)^4+cap1 u*(1-w)^3+cap2 u*(1-w)^2+cap3 u*(1-w)+cap4 u)) := by
  dsimp [capTop,farCap,cap0,cap1,cap2,cap3,cap4]; ring

def doubleStarPoly (u : F) : F :=
  1+27*u+197*u^2+754*u^3+1825*u^4+3015*u^5+3550*u^6+
  3015*u^7+1825*u^8+754*u^9+197*u^10+27*u^11+u^12

/-- Pair products of the five Newton-binomial polynomials in the cap.
    Row ij is the explicit coefficient of cap_i cap_j after summing over r
    and multiplying by (1-u)^9. Mixed rows include both orders. -/
def capPair (u : F) : F :=
  let R := 1-u
  cap0 u*cap0 u*(1*R^8) +
  2*cap0 u*cap1 u*(1*R^7) +
  2*cap0 u*cap2 u*(1*R^6) +
  2*cap0 u*cap3 u*(1*R^5) +
  2*cap0 u*cap4 u*(1*R^4) +
  cap1 u*cap1 u*(2*R^6 - 1*R^7) +
  2*cap1 u*cap2 u*(3*R^5 - 2*R^6) +
  2*cap1 u*cap3 u*(4*R^4 - 3*R^5) +
  2*cap1 u*cap4 u*(5*R^3 - 4*R^4) +
  cap2 u*cap2 u*(6*R^4 - 6*R^5 + 1*R^6) +
  2*cap2 u*cap3 u*(10*R^3 - 12*R^4 + 3*R^5) +
  2*cap2 u*cap4 u*(15*R^2 - 20*R^3 + 6*R^4) +
  cap3 u*cap3 u*(20*R^2 - 30*R^3 + 12*R^4 - 1*R^5) +
  2*cap3 u*cap4 u*(35*R^1 - 60*R^2 + 30*R^3 - 4*R^4) +
  cap4 u*cap4 u*(70*R^0 - 140*R^1 + 90*R^2 - 20*R^3 + 1*R^4)

set_option maxHeartbeats 2000000

/-- Exact finite algebra for the sum of both cap modes, including their cross term. -/
theorem single_bridge_sum (u : F) :
    let R := 1-u
    let A := 1+u
    let B := 1+u+u^2
    capPair u*A^5*B + 2*farCap u*B*(cap0 u*R^8*A^4+cap1 u*R^7*A^3+
      cap2 u*R^6*A^2+cap3 u*R^5*A+cap4 u*R^4) + (farCap u)^2*R^8*A^5 =
      4*u^2*doubleStarPoly u*R^8 := by
  dsimp [capPair,farCap,cap0,cap1,cap2,cap3,cap4,doubleStarPoly]; ring

def laurN (z : F) : F := 16-40*z+44*z^2-26*z^3-67*z^4

/-- The first five Laurent coefficients and all of the principal part. -/
theorem laurent_jet (z : F) :
    let u := z-1
    512*(4*u^2*doubleStarPoly u) - (1-u)^9*(1+u+u^2)*laurN z =
        z^5*(18688-59136*z^1+52736*z^2+12896*z^3-24608*z^4-51936*z^5+110224*z^6-78260*z^7+16241*z^8+3295*z^9-67*z^10) := by
  dsimp [doubleStarPoly,laurN]; ring

/-- For m intermediate chain transfers, the cross term contains
    2*(4u²/(1-u)^4)*u^(2m)*2. At u=-1 its value is one, before extracting
    the factor (1-u)^(-(5+2m)) from the pole (1-u²)^(-(5+2m)). -/
theorem leading_cross (m : ℕ) :
    2*(4:ℚ)*(-1)^(2*m)*2 / (1-(-1))^4 = 1 := by
  rw [pow_mul]; norm_num

theorem first_cap_moment (u : F) :
    farCap u*u+cap0 u+2*cap1 u+3*cap2 u+4*cap3 u+5*cap4 u = 2*u*(1-u) := by
  dsimp [farCap,cap0,cap1,cap2,cap3,cap4]; ring

end

open scoped BigOperators

/-- A positive moment Gram form at each length excludes even an eventually
    valid constant-coefficient recurrence. Analytic strict positivity for our
    cap follows from its nonzero first sine mode and the interval spectrum. -/
theorem positive_hankel_excludes (h : ℕ → ℝ) (m n : ℕ) (c : Fin (n+1) → ℝ)
    (hp : 0 < ∑ i, ∑ j, c i*c j*h (m+i.val+j.val)) :
    ¬ (∀ k ≥ m, (∑ j, c j*h (k+j.val)) = 0) := by
  intro recur
  have rows (i : Fin (n+1)) : (∑ j, c j*h (m+i.val+j.val)) = 0 :=
    recur _ (Nat.le_add_right m i.val)
  have ident : (∑ i, ∑ j, c i*c j*h (m+i.val+j.val)) =
      ∑ i, c i * (∑ j, c j*h (m+i.val+j.val)) := by
    simp only [Finset.mul_sum,mul_assoc]
  rw [ident] at hp
  simp [rows] at hp

abbrev Pt := ℤ × ℤ
def adjacent (p q : Pt) := decide ((p.1-q.1).natAbs+(p.2-q.2).natAbs=1)
def allEdges : List Pt → ℕ
  | [] => 0
  | p::ps => (ps.filter (adjacent p)).length + allEdges ps
def pairs (a b c : Pt) : List (List Pt) := [[a,b],[b,c],[c,a]]
def horizontalExtras := (pairs (-1,0) (0,1) (0,-1)).bind fun left =>
  (pairs (2,0) (1,1) (1,-1)).map fun right =>
    allEdges (([(0,0),(1,0)] : List Pt) ++ left ++ right) - 5

theorem embedded_chords :
    [0,1,2].map (fun d => (horizontalExtras.filter (fun k => k==d)).length) =
      [2,6,1] := by decide

/-- States are the multidegrees in {0,1,2}^5, encoded in base three.
    Digits 0,1 are left leaf edges, digit 2 the shared bridge,
    and digits 3,4 the right leaf edges. -/
def digit (i j : ℕ) := i / 3^j % 3
def grade (i : ℕ) := (List.range 5).foldl (fun n j => n+digit i j) 0
def fits (i j : ℕ) := (List.range 5).all (fun k => decide (digit j k ≤ digit i k))
def once (j : ℕ) := (List.range 5).all (fun k => decide (digit j k ≤ 1))
def oddPairs (i : ℕ) :=
  let a := digit i 0 % 2
  let b := digit i 1 % 2
  let c := digit i 2 % 2
  let p := digit i 3 % 2
  let q := digit i 4 % 2
  (a+b+p+q+(a+b+c)%2+(c+p+q)%2)/2

/-- True source-parity transfer, then Euler's identity lambda E(log lambda)=E(lambda). -/
def actual (u : ℚ) : ℚ := Id.run do
  let mut vec := (Array.mkArray 243 (0:ℚ)).set! 0 1
  let mut eig := vec
  let mut dlog := Array.mkArray 243 (0:ℚ)
  for i in [1:243] do
    let mut lower : ℚ := 0
    let mut feedback : ℚ := 0
    let mut oldLog : ℚ := 0
    for j in [1:i+1] do
      if fits i j then
        if once j then lower := lower + vec[i-j]!
        if j<i && oddPairs j == 0 then
          feedback := feedback + eig[j]! * vec[i-j]!
          oldLog := oldLog + eig[j]! * dlog[i-j]!
    let k := oddPairs i
    if k == 0 then
      eig := eig.set! i lower
      dlog := dlog.set! i ((grade i : ℚ)*lower-oldLog)
    else
      vec := vec.set! i ((u^k*lower-feedback)/(1-u^k))
  return dlog[242]! / 10

def candidate (u : ℚ) := 4*u^2*doubleStarPoly u/((1-u)^9*(1+u)^5*(1+u+u^2))
theorem actual_quarters : actual (1/4)=candidate (1/4) := by native_decide
theorem actual_thirds : actual (2/3)=candidate (2/3) := by native_decide

theorem alternating_constants :
    ((16-40+44-26-67 : ℚ)/512 = -73/512) ∧
    (18 * (-(73:ℚ)/512) = -657/256) := by norm_num

#print axioms cap_partial_fractions
#print axioms single_bridge_sum
#print axioms laurent_jet
#print axioms leading_cross
#print axioms first_cap_moment
#print axioms positive_hankel_excludes
#print axioms embedded_chords
#print axioms actual_quarters
#print axioms actual_thirds
#print axioms alternating_constants
end BridgeJets143
