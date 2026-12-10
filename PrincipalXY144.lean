import FourCap144
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace PrincipalXY144
open FourCap144
abbrev RatVec := Array ℚ
abbrev RatMat := Array RatVec
def orbit (k : ℕ) (t : ℚ) (i j : ℕ) : ℚ := (List.range (k+1)).foldl
  (fun a h => if h≤i ∧ h≤j ∧ j-h≤k-i then
    a+(Nat.choose i h:ℚ)*(Nat.choose (k-i) (j-h):ℚ)*t^(i+j-2*h) else a) 0
def transfer (k : ℕ) (t : ℚ) : RatMat := (Array.range (k+1)).map fun i =>
  (Array.range (k+1)).map fun j =>
    t^((i+i%2)/2) * orbit k t i j * t^((j+j%2)/2)
def dot (a b : RatVec) := (Array.range a.size).foldl (fun s i => s+a[i]!*b[i]!) 0
def applyR (a : RatMat) (v : RatVec) := a.map (fun row => dot row v)
def power (a : RatMat) : ℕ → RatVec → RatVec
  | 0,v => v
  | n+1,v => applyR a (power a n v)
def columns (k : ℕ) (t : ℚ) :=
  let inds := Array.range (k+1)
  let a := transfer k t
  inds.map (fun j => power a 18 (inds.map fun i => if i==j then (1:ℚ) else 0))
def perron (k : ℕ) (l h : ℚ) : V :=
  let c := columns k l
  let d := columns k h
  (Array.range (k+1)).map fun i =>
    if i=0 then exact 1 else
      let lo := (Array.range (k+1)).foldl (fun z j => min z ((c[j]!)[i]!/(d[j]!)[0]!)) ((c[0]!)[i]!/(d[0]!)[0]!)
      let hi := (Array.range (k+1)).foldl (fun z j => max z ((d[j]!)[i]!/(c[j]!)[0]!)) ((d[0]!)[i]!/(c[0]!)[0]!)
      rounded lo hi (c.all (fun row => decide (0<row[0]!)))

def halfRoot (t : ℚ) := (List.range 96).foldl (fun lh _ =>
  let m := (lh.1+lh.2)/2
  if 2*m<t*(1+m^2) then (m,lh.2) else (lh.1,m)) ((0:ℚ),(1:ℚ))
def second (k : ℕ) (l h : ℚ) (v : V) : V :=
  let fl := (halfRoot l).1
  let fh := (halfRoot h).2
  let nums := (Array.range (k+1)).map fun i => (Array.range (k+1)).foldl (fun s j =>
    s+ (⟨orbit k fl i j*l^((j+j%2)/2),orbit k fh i j*h^((j+j%2)/2),true⟩:Iv)*v[j]!) (exact 0)
  (Array.range (k+1)).map fun j => if j=0 then exact 1 else nums[j]!/nums[0]!

def columnRows (k : ℕ) (v : V) : M := (Array.range 4).map fun (i : ℕ) =>
  let a := if i==0 then exact 0 else exact (i:ℚ)*v[i-1]!
  let b := if i==k then exact 0 else exact (k-i)*v[i+1]!
  let z : ℚ := (k:ℚ)+1-2*((i+i%2:ℕ):ℚ)
  #[v[i]!,exact z*v[i]!,a+b,exact (if i%2==0 then 1 else -1)*(a-b)]
def det3 (a b c : V) : Iv :=
  a[0]!*(b[1]!*c[2]!-b[2]!*c[1]!) - a[1]!*(b[0]!*c[2]!-b[2]!*c[0]!) +
  a[2]!*(b[0]!*c[1]!-b[1]!*c[0]!)
def det4 (m : M) : Iv := (Array.range 4).foldl (fun s j =>
  let ix := (Array.range 4).filter (· != j)
  let sub (i : ℕ) := ix.map (fun h => (m[i]!)[h]!)
  s+exact (if j%2==0 then 1 else -1)*(m[0]!)[j]!*det3 (sub 1) (sub 2) (sub 3)) (exact 0)
def both (k : ℕ) (l h : ℚ) (s t u v : ℚ) : Bool :=
  let vec := perron k l h
  inside (det4 (columnRows k vec)) s t && inside (det4 (columnRows k (second k l h vec))) u v

theorem genuine_stars : (
    both 3 (1/3) (1/3) (3962/10^6) (3963/10^6) (10822/10^6) (10823/10^6) &&
    both 3 (1/5) (1/5) (183/10^6) (184/10^6) (1428/10^6) (1429/10^6) &&
    both 4 (1/3) (1/3) (2354/10^6) (2355/10^6) (12823/10^6) (12824/10^6)) = true := by native_decide

def ex (t : ℚ) := 3*t^6+5*t^4+5*t^2-1
def exLo : ℚ := 410695654/10^9
def exHi : ℚ := 410695655/10^9
theorem exceptional_star : ex exLo<0 ∧ 0<ex exHi ∧
    both 4 exLo exHi (-19/1000) (-18/1000) (55/1000) (56/1000) = true := by native_decide

/-- A nonzero minor rules out any scalar eigenvalue and all three uniform
    real XY+field coefficients simultaneously. -/
theorem only_zero (a : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℝ)
    (ha : a.det ≠ 0) (h : a.mulVec w=0) : w=0  := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det a).mpr (isUnit_iff_ne_zero.mpr ha))
  simpa using h

theorem exceptional_strict (a b : ℝ) (ha : 0<a) (h : a<b) :
    3*a^6+5*a^4+5*a^2-1 < 3*b^6+5*b^4+5*b^2-1 := by
  have h2 := pow_lt_pow_left h ha.le (by decide : 2≠0)
  have h4 := pow_lt_pow_left h ha.le (by decide : 4≠0)
  have h6 := pow_lt_pow_left h ha.le (by decide : 6≠0)
  linarith

def exceptionalThreeMinor : Iv :=
  let m := columnRows 3 (perron 3 exLo exHi)
  det3 ((m[0]!).extract 0 3) ((m[1]!).extract 0 3) ((m[2]!).extract 0 3)

/-- At the exceptional temperature the common quadratic has a root above
    one, while the three nonvacuum rows have total restricted mass below 0.41. -/
theorem exceptional_partial_rank :
    inside exceptionalThreeMinor (187/1000) (188/1000) = true ∧
    -5*exLo^4+(218*exHi^4+452*exHi^2-82)/27 < 0 ∧
    ((transfer 3 exHi).extract 1 4).all (fun row =>
      decide (((row.extract 1 4).foldl (·+·) 0) < (41:ℚ)/100)) = true := by native_decide

#print axioms exceptional_partial_rank

#print axioms genuine_stars
#print axioms exceptional_star
#print axioms only_zero
#print axioms exceptional_strict
end PrincipalXY144
