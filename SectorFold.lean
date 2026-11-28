import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

namespace SectorFold

-- Normalized partition polynomial for two independently controlled bonds.
def z (a b c d u v : ℝ) := a+b*u+c*v+d*u*v
theorem mixed_difference (a b c d u v : ℝ) :
    z a b c d u v - z a b c d u 0 - z a b c d 0 v + z a b c d 0 0 = d*u*v := by
  unfold z; ring
theorem pressure_cross_product (a b c d u v : ℝ) :
    a*z a b c d u v - (a+b*u)*(a+c*v) = u*v*(a*d-b*c) := by unfold z; ring

-- Fold all interface microstates with the same Hamming distance.
-- The bin at d stores the sum of the base pair weights with that distance.
open scoped BigOperators
open Classical in
theorem hamming_fold {S D : Type*} [Fintype S] [Fintype D]
    (p : S → ℝ) (dist : S → S → D) (kernel : D → ℝ) :
    (∑ x, ∑ y, p x * p y * kernel (dist x y)) =
    ∑ d, (∑ x, ∑ y, if dist x y = d then p x*p y else 0)*kernel d := by
  classical
  symm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  simp [ite_mul]

-- A permutation keeps the Hamming law unchanged. The successor path
-- distinguishes a correlated adjacent pair from a correlated end pair.
noncomputable def avg (f : ℝ → ℝ) := (f 1+f (-1))/2
noncomputable def nextRow (adjacent : Bool) (c t v : ℝ) :=
  avg fun a => avg fun b => avg fun d =>
    (1+c*a*(if adjacent then b else d)) *
    (avg fun x => avg fun y => avg fun z =>
      (1+v*a*x)*(1+v*b*y)*(1+v*d*z)*(1+t*x*y)*(1+t*y*z))
theorem row_obstruction (c t v : ℝ) :
    nextRow true c t v - nextRow false c t v = c*v^2*t*(1-t) := by
  unfold nextRow avg
  ring

-- Exact finite block. On a 4x3 sheet horizontal subgraphs are classified
-- by their odd vertices and degree. Both copies must match the chosen
-- vertical mask, so their source polynomials multiply.
abbrev Poly := Array Int
def bonds : List Nat := (List.range 12).bind fun i =>
  (if i/3<3 then [2^i+2^(i+3)] else []) ++
  (if i%3<2 then [2^i+2^(i+1)] else [])
def sheet : Array (Array Nat) := Id.run do
  let mut terms := #[(0,0)]
  for e in bonds do
    let old := terms
    for (s,k) in old do terms := terms.push (s ^^^ e,k+1)
  let mut hist := Array.mkArray 4096 (Array.mkArray 18 0)
  for (s,k) in terms do
    let row := hist[s]!
    hist := hist.set! s (row.set! k (row[k]!+1))
  return hist
def sectors : Array Poly := Id.run do
  let mut ps := Array.mkArray 4 (Array.mkArray 45 (0:Int))
  let hist := sheet
  for s in [:4096] do
    let first := if s.testBit 4 then 1 else 0
    let second := if s.testBit 7 then 1 else 0
    let b := first+2*second
    let k := ((List.range 12).filter s.testBit).length-first-second
    let mut p := ps[b]!
    let counts := hist[s]!
    for i in [:18] do
      if counts[i]! != 0 then
        for j in [:18] do
          let n := k+i+j
          p := p.set! n (p[n]!+Int.ofNat (counts[i]!*counts[j]!))
    ps := ps.set! b p
  return ps
def mul (a b : Poly) : Poly := Id.run do
  let mut v := Array.mkArray (a.size+b.size-1) (0:Int)
  for i in [:a.size] do
    for j in [:b.size] do v := v.set! (i+j) (v[i+j]!+a[i]!*b[j]!)
  return v
def determinant : Poly :=
  let p := sectors
  (mul p[0]! p[3]!).zipWith (mul p[1]! p[2]!) (·-·)
def expandEven (a : Array Int) : Poly := Id.run do
  let mut out := Array.mkArray (2*a.size-1) (0:Int)
  for i in [:a.size] do out := out.set! (2*i) a[i]!
  return out
def positiveFactor : Array Int := #[1,10,101,786,5204,29342,142975,599226,
  2153623,6615844,17411258,39840520,81884563,159007326,302408065,554760978,
  924975764,1317635946,1536025149,1430587786,1059497850,634658738,317732741,
  135978534,49276627,14606264,3405148,605260,80415,7938,579,30,1]
def target := expandEven (#[0] ++ mul #[1,-6,15,-20,15,-6,1] positiveFactor)
theorem slab_det : determinant = target ++ Array.mkArray (89-target.size) 0 ∧
    positiveFactor.all (fun a => decide (0<a)) = true := by native_decide
#print axioms hamming_fold
#print axioms slab_det
theorem replica_square {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (p : Ω → ℝ) (spin : Ω → ι → ℝ) (t : ℝ) :
    (∑ x, ∑ y, p x * p y * ∏ i, (t*spin x i*spin y i + 1)) =
    ∑ S : Finset ι, t^S.card * (∑ x, p x * ∏ i ∈ S, spin x i)^2 := by
  classical
  simp_rw [Fintype.prod_add, Finset.prod_const_one, mul_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- Put the subset sum outside both copies.
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset (Finset ι)))]
  apply Finset.sum_congr rfl
  intro S _
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, pow_two, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem sector_tail {ι : Type*} [DecidableEq ι] (sites : Finset ι)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (m : Finset ι → ℝ)
    (hm : ∀ S, |m S| ≤ 1) :
    (∑ S ∈ sites.powerset, if sites.card < 2*S.card then
        (r^2)^S.card * (m S)^2 else 0) ≤ (2*r)^sites.card := by
  calc
    _ ≤ ∑ _S ∈ sites.powerset, r^sites.card := by
      apply Finset.sum_le_sum
      intro S _
      split_ifs with h
      · have hsq : (m S)^2 ≤ 1 := by
          obtain ⟨ha,hb⟩ := abs_le.mp (hm S)
          nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+m S by linarith)]
        calc
          _ ≤ (r^2)^S.card * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ ≤ _ := by rw [mul_one, ← pow_mul]; exact pow_le_pow_of_le_one hr hr' h.le
      · exact pow_nonneg hr _
    _ = _ := by simp [Finset.card_powerset, mul_pow]

theorem log_tail (b e : ℝ) (hb : 1 ≤ b) (he : 0 ≤ e) :
    Real.log (b+e) - Real.log b ≤ e := by
  have h : 0 < b := by linarith
  have h' : 0 < b+e := by linarith
  rw [← Real.log_div h'.ne' h.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos h' h)).trans
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff h).mpr
  nlinarith [mul_nonneg he (sub_nonneg.mpr hb)]
end SectorFold
