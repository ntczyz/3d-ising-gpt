import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace RG29Seam
structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
def dot (x y : Four) := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d
-- Coordinates of the four unnormalized Fourier moments, ordered 1,s1,s2,s1*s2.
def moments (x : Four) : Four :=
  ⟨x.a+x.b+x.c+x.d,-x.a-x.b+x.c+x.d,-x.a+x.b-x.c+x.d,x.a-x.b-x.c+x.d⟩
def seam (t : ℝ) (x : Four) : Four :=
  let p := (1+t)^2
  let z := 1-t^2
  let m := (1-t)^2
  ⟨p*x.a+z*x.b+z*x.c+m*x.d,z*x.a+p*x.b+m*x.c+z*x.d,
   z*x.a+m*x.b+p*x.c+z*x.d,m*x.a+z*x.b+z*x.c+p*x.d⟩
theorem feedback (t : ℝ) (x y : Four) :
    dot x (seam t y) = (moments x).a*(moments y).a+
    t*((moments x).b*(moments y).b+(moments x).c*(moments y).c)
    +t^2*(moments x).d*(moments y).d := by
  unfold dot seam moments
  dsimp
  ring
theorem spectrum (t : ℝ) (x : Four) :
    moments (seam t x) =
    ⟨4*(moments x).a,4*t*(moments x).b,4*t*(moments x).c,4*t^2*(moments x).d⟩ := by
  unfold moments seam
  dsimp
  congr 1 <;> ring
theorem inverseWalsh (x : Four) :
    let y := moments x
    (Four.mk (y.a-y.b-y.c+y.d) (y.a-y.b+y.c-y.d)
      (y.a+y.b-y.c-y.d) (y.a+y.b+y.c+y.d)) =
    ⟨4*x.a,4*x.b,4*x.c,4*x.d⟩ := by
  unfold moments
  dsimp
  congr 1 <;> ring
theorem flipInvariant (t : ℝ) (x y : Four)
    (h₁ : (moments x).b=0) (h₂ : (moments x).c=0) :
    dot x (seam t y) = (moments x).a*(moments y).a+
      t^2*(moments x).d*(moments y).d := by rw [feedback,h₁,h₂]; ring

-- q=9/14. Bit 5 is vertex 0 and bit 0 vertex 5.
def edges : List (Nat × Nat) := [(5,4),(4,3),(3,2),(2,5),(1,0),(4,1),(3,0)]
def mismatches (x y : Nat) :=
  (edges.filter (fun e => x.testBit e.1 != x.testBit e.2)).length+
    ((List.range 6).filter (fun i => (x ^^^ y).testBit i)).length
def weight (x y : Nat) :=
  let k := mismatches x y
  9^k*14^(13-k)
def start (x : Nat) : Nat :=
  let old := x/4
  let pair := x%4
  let typ := if old==0 || old==15 then 0 else if old==5 || old==10 then 3
    else if ([3,6,9,12] : List Nat).contains old then 2 else 1
  let aligned := pair==0 || pair==3
  if typ==0 then (if aligned then 1000000000 else 978715166)
  else if typ==1 then (if aligned then 946579583 else 926431793)
  else if typ==2 then (if aligned then 937259024 else 917309621)
  else (if aligned then 913571335 else 894126121)
def mat := ((List.range 64).map (fun j => ((List.range 64).map (fun i => weight i j)).toArray)).toArray
def step (m : Array (Array Nat)) (v : Array Nat) :=
  ((List.range 64).map fun j => (List.range 64).foldl (fun a i => a+(m[j]!)[i]!*v[i]!) 0).toArray
def cert :=
  let m := mat
  let v := (step m)^[8] (((List.range 64).map start).toArray)
  let w := step m v
  (List.range 64).all fun j =>
    v[j]! > 0 && 5089464779141*14^13*v[j]! ≤ 10^12*w[j]! &&
    10^12*w[j]! ≤ 5089464782009*14^13*v[j]!
theorem tubeCertificate : cert = true := by native_decide
end RG29Seam

