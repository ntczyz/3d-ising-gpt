import Pair32
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Module.LinearMap.Basic
namespace Width34
open Pair32
def sew (x y : Nat) := hor 4 (x%256)+dif 4 (x%256) (y%256)+hor 1 (x/256)+
  dif 1 (x/256) (y/256)+dif 1 ((x/64)%4) (x/256)
theorem real_edges : ∀ x y : Fin 1024, sew x y = hor 5 x + dif 5 x y := by native_decide
def keys := tab 1024 (canon 5)
def reps := (idx 1024).filter (fun x => keys[x]! == x)
def bar (x : Nat) := keys[x ^^^ 409]!
def rows : List (List Nat) :=
  [[17,18,29,30],[65,66,125,126],[81,82,93,94],[68,72,116,120],[69,74,117,122],
   [77,78,113,114],[209,210,221,222],[273,285,289,301],[97,98,109,110],[70,73,118,121]]
def sg (r : List Nat) (x : Nat) : Int :=
  (if r[0]! == x then 1 else 0) - (if r[1]! == x then 1 else 0) -
  (if r[2]! == x then 1 else 0) + (if r[3]! == x then 1 else 0)
def isEven (x : Nat) := dif 5 x 0 % 2 == 0
def side := (rows.take 5).join
def keep := reps.filter (fun x => side.contains x || (!side.contains (bar x) && x<bar x))
def free := keep.filter (fun x => !((rows.take 5).any (fun r => r[3]! == x)))
theorem sizes : reps.length=152 ∧ keep.length=76 ∧ free.length=71 ∧
    reps.all (fun x => bar (bar x)==x && bar x != x && hor 5 x + hor 5 (bar x) == 13 &&
      isEven x != isEven (bar x)) := by native_decide
theorem row_supports : rows.join.eraseDups.length=40 ∧ rows.join.all (fun x => reps.contains x) ∧
    rows.all (fun r => r.all (fun x => hor 5 x == hor 5 r[0]! && isEven x == isEven r[0]!)) := by native_decide
-- Checkerboard transports each pattern into its partner up to a global sign.
theorem checker_constraints : (rows.take 5).all (fun r => (rows.drop 5).any
    (fun t => ([1,-1] : List Int).any (fun s =>
      reps.all (fun x => sg r x == s*sg t (bar x))))) = true := by native_decide
-- For each physical longitudinal distance d and target orbit j, compute
-- (l V_d)_j, with l a signed four-orbit relation. These convolutions suffice
-- coefficientwise for V(q)=sum q^d V_d at every temperature.
def signedHist (r : List Nat) : Array Int := Id.run do
  let mut h := Array.mkArray (11*1024) (0:Int)
  let key := keys
  for y in r do
    let s := sg r y
    for x in idx 1024 do
      let k := (dif 5 x y)*1024+key[x]!
      h := h.set! k (h[k]!+s)
  return h
def coefficientCheck (r : List Nat) := Id.run do
  let hist := signedHist r
  for d in idx 11 do
    for j in reps do
      let rhs := rows.foldl (fun a t => a+hist[d*1024+t[0]!]!*sg t j) (0:Int)
      if hist[d*1024+j]! != rhs then return false
  return true
theorem closed_all_coefficients : rows.all coefficientCheck = true := by native_decide
-- Linear extension of a table of exact coefficient identities.
open scoped BigOperators in
theorem extend_coefficients {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (c : κ → ℝ) (r : κ → ι → ℝ) (v : ι → ℝ)
    (h : ∀ i, a i=∑ j, c j*r j i) (hv : ∀ j, ∑ i, r j i*v i=0) :
    ∑ i, a i*v i=0 := by
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp_rw [mul_assoc, ← Finset.mul_sum, hv, mul_zero]
-- On the complex e-eigenspace of J with e²=-1, M + J M J^{-1}
-- equals (I + e^{-1} J) M. This identity also holds in the split test fields.
theorem lane_project {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (M J : V →ₗ[K] V) (e : K) (v : V) (h : J v=e • v) :
    M v - J (M (J v)) = M v - e • J (M v) := by simp [h]
end Width34

