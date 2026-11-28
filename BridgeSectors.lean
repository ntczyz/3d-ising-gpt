import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace BridgeSectors
-- Ordered coordinates in the four-terminal Pfaffian:
-- (12,34), (13,24), (14,23).
structure Six where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
def pf (p : Six) := p.a*p.b-p.c*p.d+p.e*p.f
def blend (u v : ℝ) (p q : Six) : Six :=
  ⟨u*p.a+v*q.a,u*p.b+v*q.b,u*p.c+v*q.c,
   u*p.d+v*q.d,u*p.e+v*q.e,u*p.f+v*q.f⟩
theorem bridge_defect (w : ℝ) (p q : Six) :
    (1-w)*pf p+w*pf q-pf (blend (1-w) w p q)
    = w*(1-w)*pf (blend 1 (-1) p q) := by
  simp [pf,blend]; ring

-- A shift of the parity sector inverts the weights along a chosen
-- edge set. The identity is checked before summing over subgraphs.
def wt (x : ℝ) (taken : Bool) := if taken then x else 1
theorem toggle_weight (x : ℝ) (hx : x≠0) (taken marked : Bool) :
    wt x (xor taken marked) = wt x marked * wt (if marked then x⁻¹ else x) taken := by
  cases taken <;> cases marked <;> simp [wt,hx]
open scoped BigOperators
theorem sector_change {E : Type*} [Fintype E] (x : E → ℝ) (hx : ∀ e,x e≠0)
    (taken marked : E → Bool) :
    (∏ e, wt (x e) (xor (taken e) (marked e))) =
    (∏ e, wt (x e) (marked e)) *
    ∏ e, wt (if marked e then (x e)⁻¹ else x e) (taken e) := by
  simp_rw [toggle_weight _ (hx _)]; rw [Finset.prod_mul_distrib]

-- Same sign reversal on a seam eliminates its odd character at all orders.
theorem sign_project (n : ℕ) (c : ℝ) :
    (c + (-1:ℝ)^n*c)/2 = if Even n then c else 0 := by
  rcases Nat.even_or_odd n with he|ho
  · rw [if_pos he,he.neg_one_pow]; ring
  · rw [if_neg (Nat.odd_iff_not_even.mp ho),ho.neg_one_pow]; ring

theorem twist_logs (A B : ℝ) (plus : 0<A+B) (minus : 0<A-B) :
    (Real.log (A+B)+Real.log (A-B))/2 =
    Real.log A + Real.log (1-(B/A)^2)/2 := by
  have hA : 0<A := by linarith
  have id : (A+B)*(A-B) = (A*A)*(1-(B/A)^2) := by field_simp; ring
  have tail : 0 < 1-(B/A)^2 := by
    have h := mul_pos plus minus
    rw [id] at h
    exact pos_of_mul_pos_right h (mul_pos hA hA).le
  rw [← Real.log_mul plus.ne' minus.ne',id,Real.log_mul (mul_pos hA hA).ne' tail.ne',
      Real.log_mul hA.ne' hA.ne']
  ring

-- Removing an odd cycle from an even-total-winding Eulerian
-- multigraph leaves an odd-winding remainder.
theorem double_length (L n m : ℕ) (first : 2*L ≤ n) (remaining : 2*L ≤ m) :
    4*L ≤ n+m := by omega

-- Averaging the four characters projects onto even winding in both
-- directions. In an Eulerian decomposition a nonzero-parity cycle
-- removed from a zero-parity configuration leaves the same parity.
def character (seam wind : Bool) : ℤ := if seam && wind then -1 else 1
theorem four_twists (x y : Bool) :
    (1+character true x+character true y+character true x*character true y) =
      (if x || y then 0 else 4) := by cases x <;> cases y <;> decide
theorem rest_parity (x y u v : Bool) (hx : xor x u=false) (hy : xor y v=false) :
    (u,v)=(x,y) := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp_all

-- Independent two-sheet enumeration. Each sheet has 9 sites, 12 bonds.
-- r=3*x+y; the only bridge given the independent weight w has r=4.
def bonds : Array Nat := Id.run do
  let mut b := #[]
  for i in [:9] do
    if i/3<2 then b := b.push (2^i+2^(i+3))
    if i%3<2 then b := b.push (2^i+2^(i+1))
  return b
def pop (m n : Nat) := ((List.range n).filter (fun i => m.testBit i)).length
def sheet : Array (Nat × Nat) := Id.run do
  let mut entries := #[(0,0)]
  for mask in bonds do
    let old := entries
    for (p,k) in old do entries := entries.push (p ^^^ mask,k+1)
  return entries
abbrev Poly := Array Int
def slab (source : Nat) : Poly × Poly := Id.run do
  let mut buckets : Array (List Nat) := Array.mkArray 512 []
  for (p,k) in sheet do buckets := buckets.set! p (k::buckets[p]!)
  let mut polys := Array.mkArray 2 (Array.mkArray 33 (0:Int))
  for (p,k) in sheet do
    let v := p ^^^ source
    let c := if v.testBit 4 then 1 else 0
    let k' := k+pop v 9-c
    let mut a := polys[c]!
    for j in buckets[v]! do a := a.set! (k'+j) (a[k'+j]!+1)
    polys := polys.set! c a
  return (polys[0]!,polys[1]!)

def times (p q : Poly) : Poly := Id.run do
  let mut out := Array.mkArray (p.size+q.size-1) (0:Int)
  for i in [:p.size] do
    for j in [:q.size] do out := out.set! (i+j) (out[i+j]!+p[i]!*q[j]!)
  return out
def plus (p q : Poly) := p.zipWith q (·+·)
def signed (p : Poly) (a : Int) := p.map (a*·)
def productLevel (p q : Poly × Poly) (level : Nat) :=
  match level with
  | 0 => times p.1 q.1
  | 1 => plus (times p.1 q.2) (times p.2 q.1)
  | _ => times p.2 q.2
def residual (level : Nat) : Poly :=
  -- a=0,b=3,c=4,d=1, in face order. Masks represent source sets.
  let pair := fun i j => productLevel (slab i) (slab j) level
  plus (plus (pair 0 27) (signed (pair 9 18) (-1)))
    (plus (pair 17 10) (signed (pair 3 24) (-1)))
def power (p : Poly) : Nat → Poly
  | 0 => #[1]
  | n+1 => times p (power p n)
def target : Poly :=
  let a := times (power #[1,0,-1] 12) (power #[1,0,1] 2)
  let b := times a #[1,0,19,0,57,0,98,0,75,0,95,0,35,0,4]
  Array.mkArray 9 0 ++ signed b 4
theorem slab_certificate :
    (residual 0).all (· == 0) = true ∧
    residual 1 = target ++ Array.mkArray (65-target.size) 0 ∧
    (residual 2).all (· == 0) = true := by native_decide
#print axioms slab_certificate
#print axioms bridge_defect
end BridgeSectors
