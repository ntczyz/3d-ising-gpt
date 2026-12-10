import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace WickTrial136
open scoped BigOperators

/-- Signed count of k-element subwords in an ordered n-element word.
Move the first element past k selected elements when omitting that element. -/
def shuffle : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => shuffle n k + (-1)^(k+1) * shuffle n (k+1)

private theorem positiveSign (k : ℕ) : (-1 : ℤ)^(2*k)=1 := by
  rw [pow_mul]; norm_num

private theorem negativeSign (k : ℕ) : (-1 : ℤ)^(2*k+1) = -1 := by
  rw [pow_succ,positiveSign]; norm_num

private def EvenRow (n : ℕ) := ∀ k,
  shuffle (2*n) (2*k) = (n.choose k : ℤ) ∧ shuffle (2*n) (2*k+1)=0
private def OddRow (n : ℕ) := ∀ k,
  shuffle (2*n+1) (2*k) = (n.choose k : ℤ) ∧ shuffle (2*n+1) (2*k+1) = (n.choose k : ℤ)

private theorem nextOdd (n : ℕ) (h : EvenRow n) : OddRow n := by
  intro k
  constructor
  · cases k with
    | zero => simp [shuffle]
    | succ k =>
      rw [show 2*(k+1) = (2*k+1)+1 by omega, shuffle, (h k).2,
        show 2*k+1+1 = 2*(k+1) by omega, positiveSign, (h (k+1)).1]
      simp
  · rw [shuffle,negativeSign,(h k).1,(h k).2]; simp

private theorem nextEven (n : ℕ) (h : OddRow n) : EvenRow (n+1) := by
  intro k
  rw [show 2*(n+1) = (2*n+1)+1 by omega]
  constructor
  · cases k with
    | zero => simp [shuffle]
    | succ k =>
      rw [show 2*(k+1) = (2*k+1)+1 by omega, shuffle, (h k).2,
        show 2*k+1+1 = 2*(k+1) by omega, positiveSign, (h (k+1)).1]
      simp [Nat.choose_succ_succ]
  · rw [shuffle, negativeSign, (h k).1, (h k).2]; ring

/-- Wedge multiplying the uniform ordered degree-2p and degree-2q tensors
has precisely this signed shuffle coefficient on each degree-2(p+q) set. -/
theorem signed_shuffle (n k : ℕ) : shuffle (2*n) (2*k) = (n.choose k : ℤ) := by
  suffices h : EvenRow n from (h k).1
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => decide
    | succ k => simp [Nat.mul_succ, shuffle]
  | succ n ih => exact nextEven n (nextOdd n ih)

/-- Scalar coefficients multiplying the fermionic degree-four and degree-six
insertions after factoring the quadratic pure-form exponential. -/
theorem local_resummation {R : Type*} [CommRing R] (a b c : R) :
    let m4 := 3*a^2+b
    let m6 := 15*a^3+15*a*b+c
    (m4-a^2 = 2*a^2+b) ∧
      (m6 - 3*a*m4 + 2*a^3 = 8*a^3 + 12*a*b + c) := by
  dsimp only; constructor <;> ring

theorem ising_local_all_orders {R : Type*} [Monoid R] (x : R) (hx : x^2 = 1) (n : ℕ) :
    x^(2*n) = 1 := by rw [pow_mul, hx, one_pow]

/-- Two scalar feedback coefficients fit all four measured moments when the
first moment Hankel determinant is nonzero. -/
theorem two_state_fit {R : Type*} [Field R] (a b c : R) (hn : b-a^2 ≠ 0) :
    let s := (c-a*b)/(b-a^2)
    let p := s*a-b
    b = s*a-p ∧ c = s*b-p*a := by
  dsimp only
  constructor
  · ring
  · field_simp [hn]
    ring

/-- Every degree-two constant recurrence through (1,a,a^2,c) forces c=a^3.
In particular the truncated quartic trial (1,1,1,-15) fails in characteristic zero. -/
theorem two_state_degeneracy {R : Type*} [CommRing R] (a c s p : R)
    (h1 : a^2 = s*a-p) (h2 : c = s*a^2-p*a) : c = a^3 := by
  calc c = (s*a-p)*a := by rw [h2]; ring
       _ = a^3 := by rw [←h1]; ring

def evalNat (x : ℝ) : List ℕ → ℝ
  | [] => 0
  | a :: t => a + x*evalNat x t

def D := [1,0,20,78,402,1640,4909,11636,17685,16840,9374,2542,376,32,1]
def A := [0,2,8,76,406,1612,5144,11408,17604,16978,9264,2676,342,16]
def B := [0,1,9,88,369,1667,5042,11632,17290,17215,9189,2664,357,13]
def T := [0,0,7,50,407,1720,5134,11276,17702,16888,9227,2834,291]
def P := [1,26,175,790,2337,4768,6963,9104,12367,13902,9249,4202,1407,232,13]

/-- Native check of the actual 3×3×2 nearest-neighbor source polynomials.
Base 2^34 exceeds the number of all subsets of the 33 distinct bonds. -/
private def squareEdges := (List.range 9).bind (fun v =>
  (if v%3 < 2 then [(v,v+1)] else []) ++ (if v/3 < 2 then [(v,v+3)] else []))
private def tab (f : ℕ → ℕ) : Array ℕ := ((List.range 512).map f).toArray
private def planarSources : Array ℕ := squareEdges.foldl (fun (a : Array ℕ) e =>
  let mask := (1 <<< e.1) ||| (1 <<< e.2)
  tab fun s => a[s]! + (a[s ^^^ mask]! <<< 34)) (tab fun s => if s=0 then 1 else 0)
private def packedSource (s : ℕ) : ℕ :=
  let a := planarSources
  (List.range 512).foldl (fun accum m => accum +
    (a[m]! * a[m ^^^ s]! <<< (34*((List.range 9).filter m.testBit).length))) 0
private def packEven (row : List ℕ) := row.foldr (fun v accum => v + (accum <<< 68)) 0

theorem cuboid_source_tables :
    packedSource 0 = packEven D ∧ packedSource 10 = packEven A ∧
    packedSource 40 = packEven B ∧ packedSource 170 = packEven T := by native_decide

theorem overpass_factor (x : ℝ) :
    evalNat x D * evalNat x T + (evalNat x B)^2 - 2*(evalNat x A)^2 =
      4*x^3*(1-x)^9 * evalNat x P := by
  simp only [D,A,B,T,P,evalNat]
  ring

private theorem eval_nonneg (x : ℝ) (hx : 0 ≤ x) (l : List ℕ) : 0 ≤ evalNat x l := by
  induction l with
  | nil => rfl
  | cons h t ih => exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg hx ih)

theorem slab_excludes_pfaffian (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    0 < evalNat x D * evalNat x T + (evalNat x B)^2 - 2*(evalNat x A)^2 := by
  rw [overpass_factor]
  have p : 0 < evalNat x P := by
    change 0 < (1 : ℕ) + x*evalNat x _
    exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg h0.le (eval_nonneg _ h0.le _))
  exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos h0 _)) (pow_pos (sub_pos.mpr h1) _)) p

abbrev Site := ℤ × ℤ × ℤ

def neighbors (p : Site) : List Site :=
  let (x,y,z) := p
  [(x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),(x,y,z+1),(x,y,z-1)]

def shortPath : List Site := [(-1,0,0),(0,0,0),(1,0,0)]
def cutEdges := shortPath.bind (fun p => ((neighbors p).filter
    (fun q => !shortPath.contains q)).map (fun q => (p,q)))

theorem cut_size : cutEdges.length = 14 ∧ cutEdges.Nodup := by decide

def ringBoundary (f : ℕ) : ℕ :=
  (List.range 8).foldl (fun p i => if f.testBit i then p ^^^ (1 <<< i) ^^^ (1 <<< ((i+1)%8))
    else p) 0

theorem detour_cycle_sources :
    (List.range 256).filter (fun f => ringBoundary f == 0) = [0,255] ∧
    (List.range 256).filter (fun f => ringBoundary f == 17) = [15,240] := by decide

private theorem cosh_Bound {u B : ℝ} (h : |u| ≤ B) : Real.cosh u ≤ Real.cosh B := by
  have hp (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by rw [←Real.exp_add]; simp
  have p := mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (le_abs_self u |>.trans h)))
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_abs u |>.trans h)))
  rw [Real.cosh_eq, Real.cosh_eq]
  apply (mul_le_mul_left (Real.exp_pos B)).mp
  nlinarith only [p,hp B,hp u]

/-- Cutting edges and averaging over a spin flip of the isolated component.
The cut interaction reverses and its magnitude is at most B. -/
theorem cut_ratio {I : Type*} [Fintype I] (e : I ≃ I) (w h : I → ℝ) (B : ℝ)
    (hw : ∀ i, 0 ≤ w i) (even : ∀ i, w (e i) = w i)
    (odd : ∀ i, h (e i) = -h i) (bound : ∀ i, |h i| ≤ B) :
    ∑ i, w i*Real.exp (h i) ≤ (∑ i, w i)*Real.cosh B := by
  have flip := e.sum_comp (fun i => w i * Real.exp (h i))
  simp only [even, odd] at flip
  have center : (∑ i, w i * Real.exp (h i)) + (∑ i, w i * Real.exp (-h i))
      = 2 * ∑ i, w i * Real.cosh (h i) := by
    rw [←Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.cosh_eq]
    ring
  have estimate := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (cosh_Bound (bound i)) (hw i))
  rw [←Finset.sum_mul] at estimate
  linarith only [estimate,center,flip]

#print axioms signed_shuffle
#print axioms local_resummation
#print axioms ising_local_all_orders
#print axioms two_state_fit
#print axioms two_state_degeneracy
#print axioms overpass_factor
#print axioms cuboid_source_tables
#print axioms slab_excludes_pfaffian
#print axioms cut_size
#print axioms detour_cycle_sources
#print axioms cut_ratio
end WickTrial136
