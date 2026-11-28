import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CausalResidual20
abbrev Poly := Array Int
abbrev State := Array Poly
def cap := 58
def bare (c : Int) : Poly := (Array.mkArray cap (0:Int)).set! 0 c
def zeroState : State := (Array.mkArray 64 (bare 0)).set! 0 (bare 1)
def sumP (a b : Poly) (sgn : Int) : Poly := Id.run do
  let mut c:=a
  for k in [:cap] do c:=c.set! k (a[k]!+sgn*b[k]!)
  return c

def delay (a : Poly) (s : Nat) : Poly := Id.run do
  let mut c:=bare 0
  for j in [:cap-s] do c:=c.set! (j+s) a[j]!
  return c

def times (a b : Poly) : Poly := Id.run do
  let mut c:=bare 0
  for i in [:cap] do
    if a[i]! != 0 then
      for j in [:cap-i] do c:=c.set! (i+j) (c[i+j]!+a[i]!*b[j]!)
  return c

def edge (a : State) (i j : Nat) : State := Id.run do
  let mut c:=a
  for s in [:64] do
    c:=c.set! s (sumP a[s]! (delay a[s ^^^ (2^i+2^j)]! 1) 1)
  return c

def vertical (a : State) : State := Id.run do
  let mut c:=a
  for s in [:64] do
    c:=c.set! s (delay a[s]! ((List.range 6).filter s.testBit).length)
  return c

def next (a : State) : State :=
  let row:=((List.range 6).filter (fun i => i%3<2)).map (fun i => (i,i+1))
  let col:=(List.range 3).map (fun i => (i,i+3))
  (row++col).foldl (fun v (i,j) => edge v i j) (vertical a)

-- Error E_h = numerator/denominator for the current slab.
def quotient (a : State) : Poly × Poly :=
  let r:=edge (edge (vertical a) 0 1) 0 3
  let z:=r[0]!
  let n:=sumP (sumP (sumP (times z r[15]!) (times r[3]! r[12]!) (-1))
      (times r[9]! r[6]!) (-1)) (times r[5]! r[10]!) 1
  (delay n 1,times z (sumP z (delay r[6]! 1) 1))

def allLayers : Array (Poly × Poly) := Id.run do
  let mut a:=zeroState
  let mut out:=#[quotient a]
  for _ in [:24] do
    a:=next a
    out:=out.push (quotient a)
  return out

def audit := Id.run do
  let q:=allLayers
  for h in [2:25] do
    let (n,d):=q[h]!
    let (r,s):=q[h-1]!
    let cross:=sumP (times n s) (times r d) (-1)
    let k:=2*h+7
    if d[0]! != 1 || s[0]! != 1 || d[1]! != 0 || d[2]! != 0 || s[1]! != 0 || s[2]! != 0 then return false
    if !((List.range k).all (fun j => cross[j]! == 0)) then return false
    if cross[k]! != (4*(h:Int)-6) || cross[k+1]! != 0 then return false
    if h>=3 then
      let m : Int := h
      if 3*cross[k+2]! != 2*(22*m^3-75*m^2+83*m-45) then return false
  return true

theorem depthTwoToTwentyFour : audit = true := by native_decide

def coefficientsAt (h : Nat) (expected : List Int) : Bool := Id.run do
  let (n,d):=allLayers[h]!
  let mut ans:=bare 0
  for (j,c) in expected.enum do ans:=ans.set! (11+2*j) c
  let rem:=sumP n (times d ans) (-1)
  return (List.range (11+2*expected.length)).all (fun j => rem[j]! == 0)
theorem recoverPrefix :
    coefficientsAt 2 [2,2,-118,-32] && coefficientsAt 3 [2,8,-36,-714] := by native_decide

end CausalResidual20
namespace CausalResidual20

-- The exterior-square operator after division by t² is B. Its reduction at
-- t=0 is a projection, so B(B-1)=tC. Work modulo t^10 in this lemma.
theorem projectionFilter {R : Type*} [Ring R] (b t c : R)
    (rel : b*(b-1)=t*c) (central : Commute t c) (k : Nat) (nil : t^k=0) :
    b^k*(b-1)^k=0 := by
  have h : Commute b (b-1) := by
    show b*(b-1)=(b-1)*b
    simp [mul_sub,sub_mul]
  rw [← h.mul_pow,rel,central.mul_pow,nil,zero_mul]

def diff {G : Type*} [AddCommGroup G] (f : Nat → G) (n : Nat) := f (n+1)-f n
def diffN {G : Type*} [AddCommGroup G] : Nat → (Nat → G) → Nat → G
  | 0, f => f
  | k+1, f => diffN k (diff f)

-- An arbitrary additive readout includes applying a row and an input vector
-- to the matrix power.
theorem powersDifference {R G : Type*} [Ring R] [AddCommGroup G]
    (g : R →+ G) (b v : R) (k n : Nat) :
    diffN k (fun j => g (b^j*v)) n = g (b^n*(b-1)^k*v) := by
  induction k generalizing v with
  | zero => simp [diffN]
  | succ k ih =>
    have h : (diff (fun j => g (b^j*v))) = fun j => g (b^j*((b-1)*v)) := by
      funext j
      simp [diff,pow_succ,sub_mul,mul_sub,mul_assoc]
    rw [diffN,h,ih,pow_succ]
    simp [mul_assoc]

theorem filteredDifferences {R G : Type*} [Ring R] [AddCommGroup G]
    (g : R →+ G) (b v : R) (k : Nat) (h : b^k*(b-1)^k=0) (n : Nat) :
    diffN k (fun j => g (b^j*v)) (n+k)=0 := by
  rw [powersDifference,pow_add,mul_assoc (b^n) (b^k),h,mul_zero,zero_mul,map_zero]

theorem extendZeros {G : Type*} [AddCommGroup G] (k : Nat) (f : Nat → G)
    (hz : ∀ n, diffN k f n=0) (starts : ∀ n, n<k → f n=0) : ∀ n, f n=0 := by
  induction k generalizing f with
  | zero => exact hz
  | succ k ih =>
    have hbase : ∀ n, n<k → diff f n=0 := by
      intro n hn
      rw [diff,starts (n+1) (Nat.succ_lt_succ hn),starts n (Nat.lt.step hn),sub_self]
    have hd := ih (diff f) hz hbase
    intro n
    induction n with
    | zero => exact starts 0 (Nat.zero_lt_succ k)
    | succ n h =>
      exact (sub_eq_zero.mp (hd n)).trans h
end CausalResidual20

namespace CausalResidual20
open scoped BigOperators

-- An interval valid on all extreme rays is valid on the whole positive cone.
theorem columnLower {ι : Type*} [Fintype ι] (n d w : ι → ℚ) (a : ℚ)
    (hw : ∀ i, 0≤w i) (hcol : ∀ i, a*d i≤n i)
    (hd : 0 < ∑ i, d i*w i) :
    a ≤ (∑ i, n i*w i)/(∑ i, d i*w i) := by
  apply (le_div_iff hd).2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcol i) (hw i)

theorem columnUpper {ι : Type*} [Fintype ι] (n d w : ι → ℚ) (a : ℚ)
    (hw : ∀ i, 0≤w i) (hcol : ∀ i, n i≤a*d i)
    (hd : 0 < ∑ i, d i*w i) :
    (∑ i, n i*w i)/(∑ i, d i*w i) ≤ a := by
  apply (div_le_iff hd).2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcol i) (hw i)
end CausalResidual20


