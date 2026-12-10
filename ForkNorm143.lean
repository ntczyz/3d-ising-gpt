import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ForkNorm143
open scoped BigOperators
def t : ℚ := 109/500
def q : ℚ := t*(1+t)^2
def gamma : ℚ := 3*t^2*((1+t)/(1-t))^2
abbrev Vec := List ℚ
abbrev Mat := List Vec
def dot (a b : Vec) : ℚ := (List.zipWith (·*·) a b).foldl (·+·) 0
def applyMat (a : Mat) (v : Vec) : Vec := a.map (fun row => dot row v)
def pop (i : ℕ) := i%2+(i/2)%2
def diag (i p : ℕ) : ℚ := t^(pop i+(pop i+p)%2)
def mat (k p : ℕ) : Mat := (List.range (2^k)).map fun i =>
  (List.range (2^k)).map fun j => diag i p*t^(pop (Nat.xor i j))
def powers (a : Mat) : ℕ → Vec → Vec
  | 0,v => v
  | n+1,v => applyMat a (powers a n v)

def intBounds (k : ℕ) (upper : Bool) : List ℕ :=
  match k with
  | 0 => [10^16]
  | 1 => [10^16,108502130104306+upper.toNat]
  | _ => [10^16,108756173182883+upper.toNat,108756173182883+upper.toNat,25945595391014+upper.toNat]
def bound (k : ℕ) (b : Bool) : Vec := (intBounds k b).map fun n => (n : ℚ)/10^16
def leftVec (k : ℕ) (v : Vec) := (List.range (2^k)).map fun i => v[i]!/diag i 0
def columnsOK (k : ℕ) : Bool := Id.run do
  let inds := List.range (2^k)
  let a := mat k 0
  let b := mat k 1
  let lo := bound k false
  let hi := bound k true
  let unit := inds.map (fun _ => (1:ℚ))
  if !(decide (lo[0]! = 1 ∧ hi[0]! = 1 ∧ dot (leftVec k hi) unit ≤ 2 ∧
               1 ≤ (applyMat a lo)[0]!)) then return false
  for i in inds do
    if !(decide (0 < lo[i]! ∧ lo[i]! ≤ hi[i]! ∧ hi[i]! ≤ 1 ∧ dot b[i]! unit ≤ q)) then
      return false
  for j in inds do
    let col := powers a 16 (inds.map (fun i => if i=j then (1:ℚ) else 0))
    for i in inds do
      if !(decide (0 < col[0]! ∧ lo[i]!*col[0]! ≤ col[i]! ∧ col[i]! ≤ hi[i]!*col[0]!)) then
        return false
  return true

theorem checked_columns : (List.range 3).all columnsOK = true := by native_decide

def corrPair (k n : ℕ) : ℚ × ℚ :=
  let a := mat k 0
  let b := mat k 1
  let lo := bound k false
  let hi := bound k true
  let l := leftVec k lo
  let h := leftVec k hi
  (dot l (powers b n lo) / (dot h hi*(applyMat a hi)[0]!^n),
   dot h (powers b n hi) / (dot l lo*(applyMat a lo)[0]!^n))

def energyPair (n : ℕ) : ℚ × ℚ :=
  let a := corrPair 0 n
  let b := corrPair 1 n
  let c := corrPair 2 n
  let lo := c.1-2*b.2+a.1
  let hi := c.2-2*b.1+a.2
  ((max 0 (max lo (-hi)))^2,(max (abs lo) (abs hi))^2)
def finite : ℚ × ℚ := (List.range 20).foldl (fun s i =>
  let e := energyPair (i+1); (s.1+e.1,s.2+e.2)) (0,0)
def upperTail : ℚ := 64*q^42/(1-q^2)
theorem finite_and_tail :
    (14561686601440 : ℚ)/10^20 < finite.1 ∧
    finite.2+upperTail < (14561686601478 : ℚ)/10^20 := by native_decide

theorem corridor :
    0 < gamma ∧ gamma < 1 ∧
    18*t^2*((14561686601478 : ℚ)/10^20)*gamma^12/(1-gamma)
      < (55810785172 : ℚ)/10^23 := by native_decide

/-- Columnwise ratio bounds pass to any nonnegative linear combination,
    in particular T^16 times its positive Perron vector. -/
theorem column_squeeze {I : Type*} [Fintype I] (l h : ℝ) (a b x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (ha : ∀ i, l*b i ≤ a i) (hb : ∀ i, a i ≤ h*b i) :
    l*(∑ i, b i*x i) ≤ ∑ i, a i*x i ∧ (∑ i, a i*x i) ≤ h*(∑ i, b i*x i) := by
  constructor <;> simp only [Finset.mul_sum, ← mul_assoc]
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (ha i) (hx i))
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hb i) (hx i))

theorem squared_interval (l x h : ℝ) (hl : l ≤ x) (hh : x ≤ h) :
    (max 0 (max l (-h)))^2 ≤ x^2 ∧ x^2 ≤ (max |l| |h|)^2 := by
  have low : max 0 (max l (-h)) ≤ |x| :=
    max_le (abs_nonneg _) (max_le (hl.trans (le_abs_self _))
      ((neg_le_neg hh).trans (neg_le_abs _)))
  have high : |x| ≤ max |l| |h| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact (hh.trans (le_abs_self _)).trans (le_max_right _ _)
    · rw [abs_of_nonpos hx]
      exact ((neg_le_neg hl).trans (neg_le_abs _)).trans (le_max_left _ _)
  rw [← sq_abs x]
  exact ⟨pow_le_pow_left (le_max_left _ _) low 2,
         pow_le_pow_left (abs_nonneg _) high 2⟩

/-- A nonnegative finite kernel of row sum at most q propagates a uniform
    pointwise bound by q at each iteration. -/
theorem iterated_rows {I : Type*} [Fintype I] (a : I → I → ℝ)
    (v : ℕ → I → ℝ) (r : ℝ) (hr : 0 ≤ r) (ha : ∀ i j, 0 ≤ a i j)
    (hs : ∀ i, (∑ j, a i j) ≤ r) (hv : ∀ i, v 0 i ≤ 1)
    (step : ∀ n i, v (n+1) i = ∑ j, a i j*v n j) :
    ∀ n i, v n i ≤ r^n := by
  intro n
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    intro i
    rw [step]
    calc
      _ ≤ ∑ j, a i j*r^n := Finset.sum_le_sum
        (fun j _ => mul_le_mul_of_nonneg_left (ih j) (ha i j))
      _ = (∑ j, a i j)*r^n := (Finset.sum_mul _ _ _).symm
      _ ≤ r*r^n := mul_le_mul_of_nonneg_right (hs i) (pow_nonneg hr _)
      _ = r^(n+1) := (pow_succ' _ _).symm

/-- Domination of all terms beyond the finite certificate by the geometric series. -/
theorem infinite_tail (a : ℕ → ℝ) (r c : ℝ) (hr : 0 ≤ r) (h1 : r<1)
    (ha : ∀ n, 0 ≤ a n) (hd : ∀ n, a n ≤ c*r^n) :
    (∑' n, a n) ≤ c*(1-r)⁻¹ := by
  have s := (hasSum_geometric_of_lt_one hr h1).mul_left c
  have sa := Summable.of_nonneg_of_le ha hd s.summable
  rw [← s.tsum_eq]
  exact tsum_le_tsum hd sa s.summable

#print axioms checked_columns
#print axioms finite_and_tail
#print axioms corridor
#print axioms column_squeeze
#print axioms squared_interval
#print axioms iterated_rows
#print axioms infinite_tail
end ForkNorm143
