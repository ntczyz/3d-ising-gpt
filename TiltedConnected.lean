import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace TiltedConnected

-- Independent conditional output spins. On adjacent edges XY,YZ the
-- product is XZ since Y²=1. Edges with four distinct endpoints factor.
theorem wedge (x y z : ℝ) : x*z-(x*y)*(y*z) = x*z*(1-y^2) := by ring
theorem disjoint (x y z w : ℝ) : x*y*z*w-(x*y)*(z*w) = 0 := by ring

-- Whole disconnected supports: the log generating function separates
-- before taking derivatives, so every mixed cumulant vanishes.
open scoped BigOperators
theorem disconnected_log {I J : Type*} [Fintype I] [Fintype J]
    (f : I → ℝ) (g : J → ℝ) (hf : (∑ i, f i) ≠ 0) (hg : (∑ j, g j) ≠ 0) :
    Real.log (∑ i, ∑ j, f i * g j) = Real.log (∑ i, f i) + Real.log (∑ j, g j) := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.log_mul hf hg]

-- 4 x 3 torus, positive-offset star convention of TiltedVector.
def xp (i : Nat) := (i+3)%12
def yp (i : Nat) := i/3*3+(i+1)%3
def spin (s i : Nat) : Int := 2*Int.ofNat ((s/2^i)%2)-1
def h (s i : Nat) := spin s i + spin s (xp i) + spin s (yp i)
def edges := (List.range 12).bind fun i =>
  [(i,xp i),(xp i,yp i),(yp i,i)]
def energy (s : Nat) := (edges.map fun (i,j) => spin s i * spin s j).sum
def adj (i : Nat) := edges.filterMap fun (j,k) =>
  if j=i then some k else if k=i then some j else none
def signedCount (s i n : Nat) := ((adj i).map fun j =>
  if (h s j).natAbs=n then (h s j).sign else 0).sum
abbrev Row := Int × Int × Int
def rows (s : Nat) : List Row := (List.range 12).map fun i =>
  (h s i, signedCount s i 1, signedCount s i 3)
def weakEnds (s : Nat) := edges.map fun (i,j) =>
  (if (h s i).natAbs=1 then 1 else 0) + (if (h s j).natAbs=1 then 1 else 0 : Nat)
def edgeCounts (s : Nat) := ((weakEnds s).count 0,(weakEnds s).count 1,(weakEnds s).count 2)
def row9 : List Row := [(1,-4,-2),(-3,-1,-3),(-1,-1,-3),(-1,0,-4),(-3,-3,-3),
  (-1,-1,-3),(-3,-2,-4),(-3,-2,-4),(-3,-2,-4),(-1,0,-4),(-3,0,-4),(-3,-2,-4)]
def row10 : List Row := [(1,-4,-2),(-1,-1,-3),(-3,-1,-3),(-1,-1,-3),(-3,-3,-3),
  (-1,0,-4),(-3,-1,-5),(-3,-2,-4),(-3,-3,-3),(-3,0,-4),(-1,0,-4),(-3,-2,-4)]
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem geometry : rows 9=row9 ∧ rows 10=row10 ∧ edgeCounts 9=(13,16,7) ∧
    edgeCounts 10=(13,16,7) ∧ energy 9=16 ∧ energy 10=16 := by decide

def mean (v : Int) (a b : ℝ) := (if v<0 then (-1:ℝ) else 1)*(if v.natAbs=1 then a else b)
def linear (r : Row) (a b : ℝ) := (r.2.1 : ℝ)*a + (r.2.2 : ℝ)*b
noncomputable def first (s : Nat) (a b : ℝ) :=
  ((rows s).map fun r => mean r.1 a b * linear r a b).sum / 2
def variance (s : Nat) (a b : ℝ) :=
  ((rows s).map fun r => (1-(mean r.1 a b)^2)*(linear r a b)^2).sum +
  ((edgeCounts s).1 : ℝ)*(1-b^2)^2 +
  ((edgeCounts s).2.1 : ℝ)*(1-a^2)*(1-b^2) + ((edgeCounts s).2.2 : ℝ)*(1-a^2)^2

theorem first_equal (a b : ℝ) : first 9 a b = first 10 a b := by
  unfold first
  rw [geometry.1,geometry.2.1]
  norm_num [row9,row10,mean,linear,Int.sign,List.sum_cons]
  ring

theorem second_split (a b : ℝ) :
    variance 9 a b - variance 10 a b = -2*(a-b)^2*(1-b^2) := by
  unfold variance
  rw [geometry.1,geometry.2.1,geometry.2.2.1,geometry.2.2.2.1]
  norm_num [row9,row10,mean,linear,Int.sign,List.sum_cons]
  ring

#print axioms second_split

-- Direct two-layer check at exp(2K)=14/9, with a common positive scale.
def targetRow (u : Nat) : Nat := ((List.range 12).map fun i =>
  if (h u i).natAbs=3 then 14^3+9^3 else 14*9*(14+9)).prod
def aligned (s u : Nat) : Nat := ((List.range 12).map fun i =>
  ((3+spin u i*h s i)/2).toNat).sum
def twoStep (s : Nat) : Nat := ((List.range 4096).map fun u =>
  let k := aligned s u
  14^k*9^(36-k)*targetRow u).sum
theorem physical_split : twoStep 9 < twoStep 10 := by native_decide
#print axioms physical_split

-- Expand about q=exp(2K)=1+x. Every term in each row has nonnegative
-- integer coefficients. A common (q+1)^12 is suppressed from both rows.
abbrev Coeff := List Nat
def addC : Coeff → Coeff → Coeff
  | [], v => v
  | u, [] => u
  | i::u,j::v => (i+j)::addC u v
def valC (x : ℝ) : Coeff → ℝ
  | [] => 0
  | i::u => i+x*valC x u
theorem val_add (x : ℝ) (u v : Coeff) :
    valC x (addC u v) = valC x u + valC x v := by
  induction u generalizing v with
  | nil => simp [addC,valC]
  | cons i u ih =>
    cases v with
    | nil => simp [addC,valC]
    | cons j v => simp only [addC,valC,Nat.cast_add,ih]; ring
def mulQ (u : Coeff) := addC u (0::u)
def mulZ (u : Coeff) := addC u (0::mulQ u)
def repeatC (f : Coeff → Coeff) : Nat → Coeff → Coeff
  | 0,u => u
  | n+1,u => f (repeatC f n u)
theorem val_repeat (x k : ℝ) (f : Coeff → Coeff)
    (hval : ∀ u, valC x (f u) = k*valC x u) (n : Nat) (u : Coeff) :
    valC x (repeatC f n u) = k^n*valC x u := by
  induction n with
  | zero => simp [repeatC]
  | succ n ih => rw [repeatC,hval,ih,pow_succ]; ring
def mono (d k : Nat) := repeatC mulQ d (repeatC mulZ k [1])
theorem val_mono (x : ℝ) (d k : Nat) :
    valC x (mono d k) = (1+x)^d*(1+x+x^2)^k := by
  have hq : ∀ u, valC x (mulQ u) = (1+x)*valC x u := by
    intro u; simp [mulQ,val_add,valC]; ring
  have hz : ∀ u, valC x (mulZ u) = (1+x+x^2)*valC x u := by
    intro u; simp [mulZ,val_add,valC,hq]; ring
  unfold mono
  rw [val_repeat _ _ _ hq,val_repeat _ _ _ hz]
  simp [valC]
def uniformStars (t : Nat) := ((List.range 12).filter fun i => (h t i).natAbs=3).length
def collective (s : Nat) := ((List.range 4096).map fun t =>
  let u := uniformStars t
  mono (aligned s t + (12-u)) u).foldr addC []
theorem val_fold (x : ℝ) (ts : List Coeff) :
    valC x (ts.foldr addC []) = (ts.map (valC x)).sum := by
  induction ts with
  | nil => simp [valC]
  | cons a ts ih => simp [val_add,ih]
noncomputable def reducedRow (s : Nat) (x : ℝ) :=
  ((List.range 4096).map fun t =>
    let u := uniformStars t
    (1+x)^(aligned s t+(12-u))*(1+x+x^2)^u).sum
theorem val_collective (s : Nat) (x : ℝ) :
    valC x (collective s) = reducedRow s x := by
  simp [collective,val_fold,reducedRow,List.map_map,Function.comp_def,val_mono]
-- Coefficients of the difference, lowest degree first. The first five
-- nonconstant orders cancel; 256 is the sixth-order residual.
def tailC : Coeff := [256,6912,91328,787072,4974960,24588080,98918500,
  332944800,956335928,2379208504,5185422245,9989091910,17127642621,
  26284125062,36256399546,45102682590,50722097081,51651070258,
  47669963191,39883256884,30235670252,20746088460,12859742848,
  7182263756,3601630986,1614306172,643046291,226021374,69466229,18454494,
  4174786,788342,120885,14458,1265,72,2]
theorem coefficients_cert : collective 10 = addC (collective 9)
    (0::0::0::0::0::0::tailC) := by native_decide
theorem all_temperature_split (x : ℝ) (hx : 0 < x) :
    valC x (collective 9) < valC x (collective 10) := by
  have nn (l : Coeff) : 0 ≤ valC x l := by
    induction l with
    | nil => simp [valC]
    | cons a l ih => simp only [valC]; positivity
  have hp : 0 < valC x tailC := by
    change 0 < (256:ℝ) + x * valC x _
    exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hx.le (nn _))
  rw [coefficients_cert,val_add]
  apply lt_add_of_pos_right
  simp only [valC, Nat.cast_zero,zero_add]
  exact mul_pos hx (mul_pos hx (mul_pos hx (mul_pos hx (mul_pos hx (mul_pos hx hp)))))
theorem reduced_row_split (x : ℝ) (hx : 0<x) : reducedRow 9 x < reducedRow 10 x := by
  simpa only [val_collective] using all_temperature_split x hx
#print axioms all_temperature_split
end TiltedConnected
