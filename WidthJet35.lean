import JetGraphs35
import Bands34

namespace WidthJet35
open JetGraphs35
abbrev Term := Nat × Nat × Int
-- First index: width variable z; second: source marker y with x=y².
def D : List Term := [(0,0,1),(1,0,-1),(1,2,-2),(2,2,-1),(2,4,-2),(3,6,1)]
def N : List Term := [(1,2,2),(2,2,20),(2,4,8),(3,2,2),(3,4,-8),(3,6,-4),(4,6,-4)]
def L : List Term := [(0,0,1),(1,2,-1)]
def times (a b : List Term) : List Term :=
  a.bind fun (i,j,s) => b.map fun (k,l,t) => (i+k,j+l,s*t)
def coeff (p : List Term) (n h : Nat) : Int :=
  (p.map fun (i,j,s) => if i=n ∧ j=h then s else 0).sum
def tab {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn (fun i : Fin n => f i.val)
def compact (p : List Term) (n : Nat) : List Term :=
  (List.range (n+1)).bind fun i => (List.range (2*i+1)).filterMap fun j =>
    let s:=coeff p i j
    if s=0 then none else some (i,j,s)
def common := times (times D (times D D)) (times L L)
def expected := times N (times D (times L L))
abbrev Vec := Array (Array Int)
def first (g : Graph) : Vec := tab g.rows.size fun i => #[if i=g.accepting then 1 else 0]
def step (g : Graph) (v : Vec) (n : Nat) : Vec :=
  g.rows.map fun row => tab (2*n+1) fun h =>
    (row.map fun (j,l,c) => if l≤h then c*(v[j]!).getD (h-l) 0 else 0).sum
def history (g : Graph) : Array Vec := Id.run do
  let mut a := #[first g]
  for n in List.range 12 do a:=a.push (step g a[n]! (n+1))
  return a
def residual (p : List Term) (a : Array Vec) (i n h : Nat) : Int :=
  (p.map fun (k,l,c) => if k≤n ∧ l≤h then c*((a[n-k]!)[i]!).getD (h-l) 0 else 0).sum
def check : Bool := Id.run do
  let q:=compact common 11
  let out:=compact expected 9
  let runs:=graphs.map fun g => (g,history g)
  let stable:=runs.all fun (g,a) =>
    (List.range g.rows.size).all fun i => (List.range 25).all fun h => residual q a i 12 h == 0
  let startOK:=(List.range 12).all fun n => (List.range (2*n+1)).all fun h =>
    ((runs.map fun (g,a) => g.factor*residual q a 0 n h).sum == coeff out n h)
  let graphOK:=graphs.all fun g => g.accepting<g.rows.size &&
    g.rows.all fun r => r.all fun (j,h,_) => j<g.rows.size && h≤2
  let polyOK:=(common++expected).all fun (i,j,_) => j≤2*i
  return stable && startOK && graphOK && polyOK
theorem all_state_polynomial_certificate : check=true := by native_decide

-- Beyond the final lag Q(E) commutes with the transfer. A zero entire
-- residual vector, unlike a zero scalar sample, propagates to every width.
theorem zero_tail {V : Type*} [Zero V] (T : V → V) (r : Nat → V) (b : Nat)
    (z : T 0=0) (h : ∀ n, b≤n → r (n+1)=T (r n)) (base : r b=0) :
    ∀ n, r (b+n)=0 := by
  intro n
  induction n with
  | zero => simpa using base
  | succ n ih => rw [Nat.add_succ,h (b+n) (by omega),ih,z]
open scoped BigOperators
theorem commute_residual {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (T : V →ₗ[R] V) (v : ℕ → V) (hv : ∀ n, v (n+1)=T (v n))
    (q : ℕ → R) (d n : ℕ) (hn : d≤n) :
    (∑ i ∈ Finset.range (d+1), q i • v (n+1-i))
      = T (∑ i ∈ Finset.range (d+1), q i • v (n-i)) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [show n+1-i=(n-i)+1 by omega, hv, map_smul]
theorem certificate_propagates {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    (T : V →ₗ[R] V) (v : ℕ → V) (hv : ∀ n, v (n+1)=T (v n))
    (q : ℕ → R) (d b : ℕ) (hb : d≤b)
    (base : (∑ i ∈ Finset.range (d+1), q i • v (b-i))=0) :
    ∀ n, (∑ i ∈ Finset.range (d+1), q i • v (b+n-i))=0 := by
  apply zero_tail T (fun m => ∑ i ∈ Finset.range (d+1), q i • v (m-i)) b (map_zero T)
  · exact fun m hm => commute_residual T v hv q d m (le_trans hb hm)
  · exact base
end WidthJet35


