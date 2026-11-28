import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Data.Nat.Bitwise

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Data.RBMap

namespace WindingSeries

theorem extremal_steps (px nx py ny pz nz L : Nat)
    (xwind : px=L+nx)
    (level : px+py+pz=nx+ny+nz)
    (length : px+nx+py+ny+pz+nz=2*L) :
    px=L ∧ nx=0 ∧ py=0 ∧ pz=0 ∧ ny+nz=L := by omega

theorem square_windings (ny nz L k : Nat) (positive : 0<L)
    (count : ny+nz=L) (periodic : ny=k*L) :
    (ny=0 ∧ nz=L) ∨ (ny=L ∧ nz=0) := by
  rcases k with _|k
  · left; simp_all
  rcases k with _|k
  · right; simp_all
  have big : 2*L ≤ (k+2)*L := Nat.mul_le_mul_right L (by omega)
  change ny=(k+2)*L at periodic
  omega

-- Shortest words contain i positive x steps and j identical negative steps.
def shuffle : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | i+1, j+1 => shuffle i (j+1) + shuffle (i+1) j

theorem shuffle_count (i j : Nat) : shuffle i j = (i+j).choose i := by
  induction i generalizing j with
  | zero => simp [shuffle]
  | succ i ih =>
    induction j with
    | zero => simp [shuffle]
    | succ j hj =>
      rw [shuffle, ih, hj]
      simpa only [Nat.succ_add] using (Nat.choose_succ_succ (i+(j+1)) i).symm

-- At degree 2L+2, cyclic pairs of adjacent inverse letters contribute
-- 6*r*C before correcting r*C triple overlaps. This polynomial identity
-- uses the unreduced multinomial count times (L+1) to avoid division.
theorem next_layer_algebra (l c : ℤ) :
    c*(2*l+2)*(2*l+1)*(l+3) - 5*(2*l+2)*c*(l+1)
       = 4*c*(l*l+l-1)*(l+1) := by ring

-- A literal power-series recurrence over edges with odd-degree mask
-- at the current frontier. Distinct geometric bonds stay distinct.
def cmp (a b : Nat × Nat) : Ordering :=
  if a.1 == b.1 then compare a.2 b.2 else compare a.1 b.1
abbrev Counts := Lean.RBMap (Nat × Nat) Int cmp
abbrev Edge := Nat × Nat

-- Enumerate the two edge choices before coalescing identical DP states.
def subsets : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | e::es => subsets es ++ (subsets es).map (fun (j,m) => (j+1, m ^^^ e))

def enumerateFrom (pay : Nat → Nat → Int) (j m : Nat) (es : List Nat) : Int :=
  ((subsets es).map (fun (k,p) => pay (j+k) (m ^^^ p))).sum

theorem edge_step (pay : Nat → Nat → Int) (j m e : Nat) (es : List Nat) :
    enumerateFrom pay j m (e::es) =
    enumerateFrom pay j m es + enumerateFrom pay (j+1) (m ^^^ e) es := by
  simp only [enumerateFrom, subsets, List.map_append, List.sum_append, List.map_map]
  congr 2
  apply List.map_congr
  rintro ⟨k,p⟩ _
  change pay (j+(k+1)) (m ^^^ (p ^^^ e)) = pay ((j+1)+k) ((m ^^^ e) ^^^ p)
  rw [Nat.xor_assoc, Nat.xor_comm e p]
  congr 1
  omega

def vertex (lx ly h x y : Nat) := (h*lx+x)*ly+y

def edges (lx ly height : Nat) : List Edge := Id.run do
  let mut es := []
  for h in [:height] do
    for x in [:lx] do
      for y in [:ly] do
        for d in [(1,0),(0,1),(0,0)] do
          let a := vertex lx ly h x y
          let b := vertex lx ly ((h+1)%height) ((x+d.1)%lx) ((y+d.2)%ly)
          es := (a,b)::es
  return es.reverse

-- Bits whose endpoint occurs for the last time must already be even.
def schedule (es : List Edge) : List (Nat × Nat) := Id.run do
  let mut seen := 0
  let mut result := []
  for (a,b) in es.reverse do
    let m := 2^a ||| 2^b
    result := (2^a ^^^ 2^b, m ^^^ (m &&& seen)) :: result
    seen := seen ||| m
  return result

def atMostBits : Nat → Nat → Bool
  | 0, m => m == 0
  | k+1, m => m == 0 || atMostBits k (m &&& (m-1))

def addEntry (c : Counts) (k : Nat × Nat) (value : Int) : Counts :=
  c.insert k (c.findD k 0 + value)

def signedCounts (lx ly height degree : Nat) (twist : Bool) : List Int := Id.run do
  let mut table : Counts := ({} : Counts).insert (0,0) 1
  let es := edges lx ly height
  for ((a,b),mask,closing) in es.zip (schedule es) do
    let cross := twist && (b / ly % lx < a / ly % lx)
    table := table.fold (fun next (j,odd) v => Id.run do
      let mut next := next
      if (odd &&& closing)==0 then
        next := addEntry next (j,odd) v
      let updated := odd ^^^ mask
      if j<degree && (updated &&& closing)==0 && atMostBits (2*(degree-j-1)) updated then
        next := addEntry next (j+1,updated) (if cross then -v else v)
      return next) ({} : Counts)
  return (List.range (degree+1)).map (fun j => table.findD (j,0) 0)

def evenCounts (lx ly height degree : Nat) : List Nat :=
  (signedCounts lx ly height degree false).map Int.toNat

-- Compute j*[t^j] log A iteratively from A*(log A)'=A'.
def logDerivative (a : List Nat) : Array Int := Id.run do
  let mut b : Array Int := #[0]
  for j in [1:a.length] do
    let mut v : Int := (j:Int)*(a[j]! : Int)
    for i in [1:j] do
      v := v-b[i]!*(a[j-i]! : Int)
    b := b.push v
  return b

-- Output is j * 2N * [t^j](p_base-p_cover) for x-doubling.
def scaledDifference (l h degree : Nat) : List Int := Id.run do
  let a := logDerivative (evenCounts l l h degree)
  let b := logDerivative (evenCounts (2*l) l h degree)
  return (List.range (degree+1)).map (fun j => 2*a[j]!-b[j]!)

theorem example_L2 : scaledDifference 2 12 10 =
    [0,0,0,0,1152,0,23040,0,204288,0,-1731840] := by native_decide

-- Normalized product for periodic and antiperiodic base copies, minus
-- the doubled periodic partition function. At its first nonzero order
-- the log has the same coefficient. Here 2*volume=80.
def twistProductDifference (l h deg : Nat) := Id.run do
  let a := (signedCounts l l h deg false).toArray
  let b := (signedCounts l l h deg true).toArray
  let c := (signedCounts (2*l) l h deg false).toArray
  return (List.range (deg+1)).map fun n =>
    ((List.range (n+1)).map fun j => a[j]! * b[n-j]!).sum - c[n]!
theorem projected_L2 : twistProductDifference 2 10 8 =
    [0,0,0,0,0,0,0,0,-7120] := by native_decide
#print axioms projected_L2

/-
Pressure normalization. Put t=tanh K and A_G(t)=sum_{even F} t^|F|.
The common log 2 and 3 log cosh K cancel in the per-site pressure
difference. For square width L>=2 let D=p(L,L)-p(2L,L), and take
longitudinal height H>2L+2 or its infinite limit.

Lift an oriented odd-x loop with positive x displacement at its shortest
length to Z^3. Zero height displacement forces L positive x steps to
be compensated by L negative steps. The y-period forces all negative
steps to be -y or all to be -z. Each word of either family is simple
on the torus: a closed proper segment needs zero net height and positive
x displacement strictly below L. For each fixed starting vertex there
are C=choose(2L,L) words per family. Every unoriented loop has a unique
orientation with positive x displacement, and r starting vertices.
This gives [t^(2L)]D=C/L. For H=2L, two extra monotone positive
families have displacement (L,0,L) and (L,L,0), doubling the coefficient.

To see why single odd loops suffice through degree 2L+2, expand log A
in connected clusters of nonempty even edge sets (the original single
polymers may equivalently be connected even edge sets). Their total
edge multiplicity is the degree. A cluster supported on a region with
no odd loop lifts identically in both covers after relabeling sheets.
Indeed split the multivariate log into contributions of exact projected
edge support by inclusion/exclusion over subgraphs. If a projected
support has an odd loop but the entire Eulerian multiset has even
winding, remove that odd loop, then split the remaining Eulerian
multiset into cycles. At least one more odd cycle is needed, bringing
the total degree to at least 4L. Below 4L an affected cluster therefore
has odd total winding. Split the original even edge sets into simple
cycles. At least one has odd winding, of length >=2L. Any additional
cycle costs >=4. A simple cycle upstairs with a repeated projected
vertex would split there into two closed walks, one of length >=2L,
leaving <=2 extra steps. A closed two-step segment would be immediate
backtracking. Thus at degrees 2L and 2L+2 only a single simple odd
loop is lost under doubling; its pressure weight is +1/N.

For r=2L+2 only the same two winding vectors occur (L>=2). For each,
lifted unrestricted words have count W=C*r*(2L+1)*(L+3)/(L+1) by
placing one extra opposing pair along one of the three axes. Among
the r circular positions for an adjacent inverse pair, each event has
6*C words. Events at two nonoverlapping pairs are impossible (remove
four steps and the path would be shorter than 2L). Each of the r
overlapping pairs of events gives C words with subword a,-a,a.
Inclusion-exclusion gives W-5*r*C cyclically reduced words, all simple
after projection by the same repeated-vertex argument. Dividing by r
and multiplying by two families yields [t^(2L+2)]D=
4*C*(L^2+L-1)/(L+1). Doubling both transverse directions counts a third
family, multiplying both displayed coefficients by 3/2. The argument
applies to these two coefficients; beyond them the edge-parity recurrence
and the logarithm include contributions with other signs.

The general combinatorial and covering argument is given in this note.
The Lean proofs check binomial interleavings, the simplification for the
second coefficient, and an independent finite edge recurrence for the
example. WindingSeries.py includes the independent simple-path walk.
-/
#print axioms edge_step
#print axioms shuffle_count
#print axioms example_L2
end WindingSeries



