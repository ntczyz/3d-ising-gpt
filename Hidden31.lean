import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Hidden31

def arm (t : ℝ) : ℕ → ℝ | 0 => 1 | n+1 => arm t n * t
theorem arm_power (t : ℝ) (n : ℕ) : arm t n=t^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [arm, ih, pow_succ]

-- Summing a free intermediate Ising spin, normalized by its two values.
theorem series_edge (a b s h : ℝ) :
    ((1+a*s)*(1+b*h)+(1-a*s)*(1-b*h))/2 = 1+(a*b)*s*h := by ring

theorem star (r a b c d : ℝ) :
    ((1+r*a)*(1+r*b)*(1+r*c)*(1+r*d)+(1-r*a)*(1-r*b)*(1-r*c)*(1-r*d))/2 =
    1+r^2*(a*b+a*c+a*d+b*c+b*d+c*d)+r^4*(a*b*c*d) := by ring

theorem common_power (t : ℝ) (L : ℕ) : -2*(arm t (L+1))^4 = -2*t^(4*L+4) := by
  rw [arm_power, ← pow_mul]
  congr 2
  omega

-- Observable covariance after a general two-class conditionally independent mixture.
def cov (p a b c d : ℝ) :=
  (p*a*c+(1-p)*b*d) - (p*a+(1-p)*b)*(p*c+(1-p)*d)
theorem mixture_cov (p a b c d : ℝ) :
    cov p a b c d = p*(1-p)*(a-b)*(c-d) := by unfold cov; ring
theorem tetrad (p a a' b b' c c' d d' : ℝ) :
    cov p a a' b b' * cov p c c' d d' =
    cov p a a' c c' * cov p b b' d d' := by simp only [mixture_cov]; ring

def size := 512
def maxDegree := 12
abbrev Table := Array Int
def atDegree (v : Table) (k m : Nat) : Int := v[k*size+m]!
def tab (f : Nat → Nat → Int) : Table :=
  Array.ofFn (fun i : Fin (13*512) => f (i.val / size) (i.val % size))
def emptyWeight := tab fun k m => if k==0 && m==0 then 1 else 0
def edges : List Nat := [3,6,24,48,192,384,9,18,36,72,144,288]
def insertEdge (v : Table) (e : Nat) := tab fun k m =>
  atDegree v k m + (if k==0 then 0 else atDegree v (k-1) (m ^^^ e))
def sourceSize (m : Nat) := ((List.range 9).filter m.testBit).length
def horizontal (v : Table) := edges.foldl insertEdge v
def layer (v : Table) :=
  let w := horizontal v
  tab fun k m => if sourceSize m ≤ k then atDegree w (k-sourceSize m) m else 0

def coeffs (v : Table) (m : Nat) := (List.range 13).map fun k => atDegree v k m
def poly : List Int → ℝ → ℝ
  | [],_ => 0
  | a::xs,t => a+t*poly xs t
def nullRow := coeffs (horizontal emptyWeight) 0
def adjacent := coeffs (horizontal emptyWeight) 34
def opposite := coeffs (horizontal emptyWeight) 130
theorem enumerated_rows :
    nullRow=[1,0,0,0,4,0,4,0,7,0,0,0,0] ∧
    adjacent=[0,0,2,0,2,0,8,0,2,0,2,0,0] ∧
    opposite=[0,0,1,0,6,0,2,0,6,0,1,0,0] := by native_decide
-- One complete hidden plane: all 12 bonds, with two vertical endpoint factors t².
theorem pair_gap (t : ℝ) :
    t^2*(poly adjacent t-poly opposite t) = t^4*(1-t^2)^4 := by
  rw [enumerated_rows.2.1,enumerated_rows.2.2]
  simp [poly]
  ring
theorem norm_value (t : ℝ) : poly nullRow t=1+4*t^4+4*t^6+7*t^8 := by
  rw [enumerated_rows.1]
  simp [poly]
  ring
theorem strictly_different (t : ℝ) (hp : 0<t) (h1 : t<1) :
    0<t^2*(poly adjacent t-poly opposite t)/poly nullRow t := by
  rw [pair_gap,norm_value]
  have hu : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+t by linarith)]
  positivity

-- Fast Walsh inversion. Each butterfly changes a Fourier row to physical spin values.
def butterfly (v : Table) (b : Nat) := tab fun k m =>
  if m.testBit b then atDegree v k (m ^^^ (2^b))-atDegree v k m
  else atDegree v k m+atDegree v k (m ^^^ (2^b))
def crossMask := 170
def dlogs (v : Table) (s : Nat) : Array Int := Id.run do
  let mut res : Array Int := #[0]
  for n in List.range 12 do
    let k := n+1
    let prod := (List.range n).foldl (fun z i => z+res[i+1]!*atDegree v (n-i) s) (0:Int)
    res := res.push ((k:Int)*atDegree v k s-prod)
  return res
def crossLog (w : Table) :=
  let v := (List.range 9).foldl butterfly w
  let rows := Array.ofFn fun s : Fin 512 => dlogs v s.val
  (List.range 12).map fun i => (List.range 512).foldl (fun a s =>
    if sourceSize (s &&& crossMask)%2==0 then a+(rows[s]!)[i+1]! else a-(rows[s]!)[i+1]!) (0:Int)
def expect (a b : Int) := ([0,0,0,0,0,0,0,-2,0,a,0,b] : List Int).enum.map
  fun j => 512*(j.1+1:Int)*j.2
set_option maxRecDepth 8000 in
theorem hidden_layers :
    let w := layer emptyWeight
    let v := layer w
    crossLog w=expect (-16) 82 ∧ crossLog v=expect (-24) (-188) ∧
      crossLog (layer v)=expect (-24) (-196) := by native_decide
-- Ratio of two layers is a scalar series, through degree 12, if these cross-products agree.
def scalarProduct (a w : Table) := tab fun k m =>
  (List.range (k+1)).foldl (fun c i => c+atDegree a i 0 * atDegree w (k-i) m) (0:Int)
set_option maxRecDepth 8000 in
theorem stable_all_sectors :
    let w := layer (layer (layer (layer (layer emptyWeight))))
    let z := layer w
    scalarProduct z w=scalarProduct w z ∧ crossLog w=expect (-24) (-196) := by native_decide
theorem propagate {α : Type*} (T a b : α → α) (v w : α)
    (ha : ∀ u, T (a u)=a (T u)) (hb : ∀ u, T (b u)=b (T u))
    (he : a v=b w) (n : ℕ) : a (T^[n] v)=b (T^[n] w) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ha,← hb,ih]
-- Exact polynomial after the log quotient denominator has been cleared.
theorem star_ratio (r : ℝ) :
   (1+6*r^2+r^4)*(1-2*r^2+r^4)^3 =
   (1-r^2)^4*((1+r^2)^4-16*r^4) := by ring
-- Remove the four corner spins. Each corner produces a t² perimeter edge.
def longer (v : Table) (e : Nat) := tab fun k m =>
  atDegree v k m + (if k<2 then 0 else atDegree v (k-2) (m ^^^ e))
def wheel := ([34,160,136,10] : List Nat).foldl longer
  (([18,48,144,24] : List Nat).foldl insertEdge emptyWeight)
set_option maxRecDepth 8000 in
theorem exact_wheel :
    let h := horizontal emptyWeight
    (List.range 512).all fun s => (s &&& crossMask != s) || (coeffs h s == coeffs wheel s)
    := by native_decide

-- Physical endpoint correlation difference before division by the empty sector.
def gapAt (v : Table) (k : Nat) := atDegree v k 34 - atDegree v k 130
def normalizedGap (v : Table) : Array Int := Id.run do
  let mut res : Array Int := #[]
  for n in List.range 13 do
    let lower := (List.range n).foldl (fun a j => a+res[j]!*atDegree v (n-j) 0) (0:Int)
    res := res.push (gapAt v n-lower)
  return res
set_option maxRecDepth 8000 in
theorem next_wheel_gap :
    let w := layer emptyWeight
    (normalizedGap w).extract 0 7=#[0,0,0,0,1,0,-4] ∧
    (normalizedGap (layer w)).extract 0 7=#[0,0,0,0,1,0,-1] := by native_decide
end Hidden31



