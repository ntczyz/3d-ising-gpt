import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace TiltedVector
set_option maxRecDepth 20000
set_option maxHeartbeats 0

-- 3x3 transverse torus; bit index i = 3*x + y. Physical Boltzmann
-- factors differ by a configuration-independent scale from q^aligned.
def locX (i : Nat) := (i+3)%9
def locY (i : Nat) := i/3*3+(i+1)%3
def bit (s i : Nat) := (s/2^i)%2
def matchBit (s i t j : Nat) : Nat := if bit s i == bit t j then 1 else 0
def alignedTri (s : Nat) := ((List.range 9).map fun i =>
  matchBit s i s (locX i) + matchBit s (locX i) s (locY i) + matchBit s (locY i) s i).foldl (·+·) 0
def alignedCross (s t : Nat) := ((List.range 9).map fun i =>
  matchBit t i s i + matchBit t i s (locX i) + matchBit t i s (locY i)).foldl (·+·) 0
abbrev Key := Nat × Nat
def exps (s : Nat) := (List.range 512).map (fun t => (alignedCross s t,alignedTri t))
def bump (k : Key) : List (Key × Nat) → List (Key × Nat)
  | [] => [(k,1)]
  | (j,c)::xs => if k=j then (j,c+1)::xs else (j,c)::bump k xs
def histogram (xs : List Key) := xs.foldr bump []
def evalTerms (f : Key → ℝ) : List Key → ℝ
  | [] => 0
  | k::ks => f k + evalTerms f ks
def evalCounts (f : Key → ℝ) : List (Key × Nat) → ℝ
  | [] => 0
  | (k,c)::xs => (c:ℝ)*f k + evalCounts f xs

private theorem eval_bump (k : Key) (xs : List (Key × Nat)) (f : Key → ℝ) :
    evalCounts f (bump k xs) = f k + evalCounts f xs := by
  induction xs with
  | nil => simp [bump,evalCounts]
  | cons a xs ih =>
    rcases a with ⟨j,c⟩
    by_cases h : k=j
    · subst j; simp [bump,evalCounts]; ring
    · simp [bump,h,evalCounts,ih]; ring

theorem histogram_exact (xs : List Key) (f : Key → ℝ) :
    evalTerms f xs = evalCounts f (histogram xs) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    change f k + evalTerms f ks = evalCounts f (bump k (histogram ks))
    rw [eval_bump,ih]

def image (s : Nat) (q y : ℝ) :=
  evalTerms (fun k => q^k.1*y^k.2) (exps s)

theorem same_energy : alignedTri 98 = 9 ∧ alignedTri 99 = 9 := by decide
private def h0 : List (Key × Nat) := [((0,27),1),((3,21),9),((6,17),27),((9,15),27),((6,15),9),((9,13),54),((12,13),81),((12,11),27),((15,13),81),((18,15),27),((9,9),3),((12,9),18),((15,11),27),((15,9),18),((18,13),54),((21,17),27),((18,9),3),((21,15),9),((24,21),9),((27,27),1)]
private theorem hist0 : histogram (exps 0) = h0 := by decide
private def h98 : List (Key × Nat) := [((9,27),1),((10,21),9),((11,17),27),((12,15),27),((11,15),9),((12,13),54),((13,13),81),((13,11),27),((14,13),81),((15,15),27),((12,9),3),((13,9),18),((14,11),27),((14,9),18),((15,13),54),((16,17),27),((15,9),3),((16,15),9),((17,21),9),((18,27),1)]
private theorem hist98 : histogram (exps 98) = h98 := by decide
private def h99 : List (Key × Nat) := [((12,27),1),((11,21),3),((13,21),6),((12,17),12),((10,17),3),((11,15),6),((14,17),12),((13,15),15),((12,15),14),((11,13),24),((13,13),66),((12,13),39),((15,15),14),((14,13),66),((12,11),12),((14,15),15),((15,13),39),((14,11),12),((16,13),24),((9,15),1),((10,13),6),((13,9),15),((12,9),6),((11,11),3),((14,9),15),((13,11),12),((15,11),12),((13,17),12),((16,11),3),((15,9),6),((17,13),6),((16,15),6),((15,17),12),((14,21),6),((18,15),1),((17,17),3),((16,21),3),((15,27),1)]
private theorem hist99 : histogram (exps 99) = h99 := by decide

-- Positive-coefficient residual after extracting all the simple factors.
def remPoly (q y : ℝ) := 1*q^6*y^14 +
  1*q^6*y^10 +
  1*q^6*y^6 +
  1*q^5*y^14 +
  1*q^5*y^10 +
  9*q^5*y^8 +
  1*q^5*y^6 +
  6*q^5*y^4 +
  2*q^4*y^14 +
  2*q^4*y^10 +
  6*q^4*y^8 +
  2*q^4*y^6 +
  30*q^4*y^4 +
  3*q^4*y^2 +
  1*q^3*y^14 +
  1*q^3*y^10 +
  15*q^3*y^8 +
  1*q^3*y^6 +
  24*q^3*y^4 +
  15*q^3*y^2 +
  3*q^3*y^0 +
  2*q^2*y^14 +
  2*q^2*y^10 +
  6*q^2*y^8 +
  2*q^2*y^6 +
  30*q^2*y^4 +
  3*q^2*y^2 +
  1*q^1*y^14 +
  1*q^1*y^10 +
  9*q^1*y^8 +
  1*q^1*y^6 +
  6*q^1*y^4 +
  1*q^0*y^14 +
  1*q^0*y^10 +
  1*q^0*y^6

theorem rem_pos {q y:ℝ} (hq : 0<q) (hy : 0<y) : 0<remPoly q y := by
  unfold remPoly
  positivity

theorem image_difference (q y : ℝ) :
    image 98 q y-image 99 q y =
    q^9*y^9*(q-1)^2*(q+1)*(y-1)*(y+1)*(y^2+1)*remPoly q y := by
  unfold image
  rw [histogram_exact, histogram_exact, hist98, hist99]
  simp only [h98,h99,evalCounts,remPoly]
  ring

theorem constant_rows (q : ℝ) :
    image 0 q 1 = (1+q^3)^9 ∧ image 98 q 1 = (q+q^2)^9 := by
  unfold image
  rw [histogram_exact, histogram_exact, hist0, hist98]
  constructor <;> simp only [h0,h98,evalCounts,one_pow,mul_one] <;> ring

theorem no_triangular_eigenvector (q y : ℝ) (hq : 1<q) (hy : 0<y) :
    ¬ ∃ lam : ℝ, ∀ (s : Nat), s<512 → image s q y = lam*y^(alignedTri s) := by
  rintro ⟨lam,he⟩
  have same : image 98 q y = image 99 q y := by
    rw [he 98 (by decide), he 99 (by decide), same_energy.1, same_energy.2]
  by_cases h : y=1
  · subst y
    have equal : image 0 q 1 = image 98 q 1 := by simp [he 0 (by decide),he 98 (by decide)]
    rw [(constant_rows q).1, (constant_rows q).2] at equal
    have gap : q+q^2 < 1+q^3 := by nlinarith [mul_pos (sq_pos_of_pos (sub_pos.mpr hq)) (show 0<q+1 by linarith)]
    exact (ne_of_gt (pow_lt_pow_left gap (by positivity) (by decide : (9:ℕ)≠0))) equal
  · have gap := image_difference q y
    rw [same,sub_self] at gap
    have hp : 0<remPoly q y := rem_pos (by linarith) hy
    have := sub_ne_zero.mpr h
    have hq' : 0<q-1 := by linarith
    have hpos : q^9*y^9*(q-1)^2*(q+1)*(y-1)*(y+1)*(y^2+1)*remPoly q y ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) this) (by positivity)) (by positivity)) hp.ne'
    exact hpos gap.symm

-- Derivative of image with respect to y at y=1. Chain rule for
-- y=exp(2 theta) multiplies the difference by 2. The alignment scores
-- of the two test inputs agree, so their conditional row sums agree.
def score (s : Nat) (q : ℝ) :=
  evalTerms (fun k => (k.2:ℝ)*q^k.1) (exps s)

theorem first_split (q : ℝ) :
    (q+1)^2 * 2*(score 98 q-score 99 q) = 24*(q-1)^2*(q+q^2)^9 := by
  unfold score
  rw [histogram_exact,histogram_exact,hist98,hist99]
  simp only [h98,h99,evalCounts]
  ring

/-!
Set q=exp(2K), y=exp(2 theta). The physical transfer row and trial
vector differ from those used here by state-independent scale factors.
Configurations 98 and 99 have the same triangular energy. Their images
split for every y>0 other than 1, since remPoly has strictly positive
coefficients. At y=1 configurations 0 and 98 have unequal row sums.
Thus optimizing theta cannot turn the triangular Gibbs ansatz into the
exact Perron vector on this torus at any finite positive K. This finite
counterexample rules out a scheme exact at *every* section; the bulk
accuracy of limits must be studied separately.

The local structure separated by this certificate can be seen without
working with full coefficient tables. Conditional on an input layer s,
the output spins are independent, with means m_i=tanh(K times the sum
of the three inputs below i).  The derivative at theta=0 of the log
image of exp(theta E) is the conditional expected triangular energy,
namely the sum over triangular edges of m_i*m_j. At input 98 all nine
means are -tanh K; at 99, three are +tanh K and six are -tanh K.
Their conditional expected energies are 27*tanh(K)^2 and 3*tanh(K)^2.
The polynomial identity first_split checks the difference, including
the chain-rule factor, for all K at once.
-/

#print axioms first_split
#print axioms image_difference
#print axioms no_triangular_eigenvector
end TiltedVector



