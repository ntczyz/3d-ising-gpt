import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace TiltedSixGraphs

abbrev Site := Int × Int
def dx (i : Nat) : Int := if i=1 then 1 else 0
def dy (i : Nat) : Int := if i=2 then 1 else 0
-- A six-bond path goes down to the common middle site between two
-- distinct upper stars i<j. k,l pick the other middle sites, and
-- p,q complete the ends on the fixed input plane.
def disp (i j k l p q : Nat) : Site :=
  (dx i-dx j+dx l-dx k+dx q-dx p,dy i-dy j+dy l-dy k+dy q-dy p)
def paths : List Site := Id.run do
  let mut ds := []
  for i in [:3] do
    for j in [:3] do
      if i<j then
        for k in [:3] do
          for l in [:3] do
            if k != i && l != j then
              for p in [:3] do
                for q in [:3] do
                  ds := disp i j k l p q :: ds
  return ds

def family (ux uy : Int) (d : Site) : Bool :=
  ((d.1-ux)%4==0 && (d.2-uy)%3==0) ||
  ((d.1+ux)%4==0 && (d.2+uy)%3==0)
def direct (ux uy : Int) (d : Site) : Bool :=
  d==(ux,uy) || d==(-ux,-uy)

set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem path_certificate : paths.length=108 ∧
    (paths.filter (family 1 0)).length=15 ∧ (paths.filter (family 1 (-1))).length=16 ∧
    (paths.filter (direct 1 0)).length=10 ∧ (paths.filter (direct 1 (-1))).length=10 := by decide

-- Each path orientation translated over the plane contributes its
-- two-source autocorrelation. The two defects give a difference of
-- four per additional matching displacement.
theorem coefficient : 2^(24-12-6) * (4*(16-15)) = (256 : Nat) := by decide

-- Reflection on layer j, carrying the lower-plane defect pair into its
-- other orientation. The outgoing lower neighbors are permuted 0↔2.
def reflectLayer (j : Int) (s : Site) : Site := (s.1, 1-j-s.1-s.2)
theorem involution (j : Int) (s : Site) : reflectLayer j (reflectLayer j s)=s := by
  obtain ⟨x,y⟩ := s
  simp [reflectLayer]
theorem bonds (j x y : Int) :
    reflectLayer j (x,y) = ((reflectLayer (j+1) (x,y)).1,(reflectLayer (j+1) (x,y)).2+1) ∧
    reflectLayer j (x+1,y) = ((reflectLayer (j+1) (x,y)).1+1,(reflectLayer (j+1) (x,y)).2) ∧
    reflectLayer j (x,y+1) = reflectLayer (j+1) (x,y) := by
  simp [reflectLayer]; constructor <;> first | constructor <;> ring | ring
theorem pair_images : reflectLayer 0 (0,0)=(0,1) ∧ reflectLayer 0 (1,0)=(1,0) := by decide
theorem periods (j x y a b m h : Int) :
    reflectLayer j (x+a*(h*m),y+b*m) =
    ((reflectLayer j (x,y)).1+a*(h*m), (reflectLayer j (x,y)).2+(-a*h-b)*m) := by
  simp [reflectLayer]
  ring

-- Independent check of the SIGNED sum of every six-bond subgraph.
-- For fixed upper-star pairs the lower-star parity is forced. Its
-- local polynomial is 1+e₂t² or e₁t+e₃t³ (eᵢ elementary symmetric).
def pairMasks (i : Nat) : List Nat :=
  let a := 2^i
  let b := 2^((i+3)%12)
  let c := 2^(i/3*3+(i+1)%3)
  [a+b,a+c,b+c]
def upperMasks : Nat → Nat → List Nat
  | _, 0 => [0]
  | 0, _+1 => []
  | i+1, k+1 => upperMasks i (k+1) ++
      (pairMasks i).bind (fun b => (upperMasks i k).map (fun a => a ^^^ b))
def spin (s i : Nat) : Int := 2 * Int.ofNat ((s/2^i)%2)-1
def lowerCoeff (s mask deg : Nat) : Int := Id.run do
  let mut v : Array Int := #[1,0,0,0,0,0,0]
  for i in [:12] do
    let a := spin s i
    let b := spin s ((i+3)%12)
    let c := spin s (i/3*3+(i+1)%3)
    let mut w := Array.mkArray 7 (0:Int)
    for j in [:deg+1] do
      if mask.testBit i then
        w := w.set! j ((if j≥1 then (a+b+c)*v[j-1]! else 0) +
          (if j≥3 then (a*b*c)*v[j-3]! else 0))
      else
        w := w.set! j (v[j]! + (if j≥2 then (a*b+b*c+c*a)*v[j-2]! else 0))
    v := w
  return v[deg]!
def delta (k order : Nat) : Int :=
  ((upperMasks 12 k).map (fun m => lowerCoeff 10 m (order-2*k)-lowerCoeff 9 m (order-2*k))).sum
theorem all_graphs : ((List.range 4).map (fun k => delta k 6)) = [0,0,4,0] := by native_decide
#print axioms all_graphs

#print axioms path_certificate
#print axioms bonds
end TiltedSixGraphs


