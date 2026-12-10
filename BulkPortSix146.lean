import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace BulkPortSix146
abbrev Edge := Nat × Nat × Nat
abbrev Graph := List Edge
def enc (a b : Nat) := 8*min a b+max a b
def addSorted {α : Type} (code : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y::ys => if code x≤code y then x::y::ys else y::addSorted code x ys
def sorted {α : Type} (code : α → Nat) (xs : List α) := xs.foldr (addSorted code) []
def whereAt (x : Nat) : List Nat → Nat
  | [] => 0
  | y::ys => if x=y then 0 else 1+whereAt x ys
def canonical (root : Nat) (es : List (Nat × Nat)) : Nat :=
  let sites := ((es.bind (fun p => [p.1,p.2])).eraseDups).erase root
  let candidates := sites.permutations.map fun tail =>
    let order := root::tail
    (sorted id (es.map (fun p => enc (whereAt p.1 order) (whereAt p.2 order)))).foldl (fun c e => 64*c+e) 0
  candidates.foldl min (64^es.length)

def circuits : Nat → Nat → List (Nat × Nat) → List (List (Nat × Nat))
  | 0,pos,es => if pos=200 then [sorted (fun p => 512*p.1+p.2) es] else []
  | n+1,pos,es => [pos+1,pos-1,pos+16,pos-16].bind fun q =>
    circuits n q ((min pos q,max pos q)::es)

def counts (n : Nat) (gs : List (Graph × Nat)) : Bool :=
  let cls := ((circuits n 200 []).eraseDups).map (canonical 200)
  let codes := gs.map fun g => canonical 0 (g.1.bind (fun e => List.replicate e.2.2 (e.1,e.2.1)))
  cls.length=(gs.map Prod.snd).sum && codes.eraseDups.length=gs.length &&
    (codes.zip gs).all (fun g => cls.count g.1=g.2.2)

def four : List (Graph × Nat) := [
  ([(0,1,1),(0,2,1),(1,3,1),(2,3,1)],4), ([(0,1,2),(0,2,2)],6),
  ([(0,1,2),(1,2,2)],12), ([(0,1,4)],4)]
def six : List (Graph × Nat) := [
  ([(0,1,1),(0,2,1),(0,3,2),(1,4,1),(2,4,1)],8),
  ([(0,1,1),(0,2,1),(1,3,1),(1,4,2),(2,3,1)],16),
  ([(0,1,1),(0,2,1),(1,3,1),(2,3,1),(3,4,2)],8),
  ([(0,1,1),(0,2,1),(1,3,1),(2,3,3)],8),
  ([(0,1,1),(0,2,1),(1,3,1),(2,4,1),(3,5,1),(4,5,1)],12),
  ([(0,1,1),(0,2,3),(1,3,1),(2,3,1)],8),
  ([(0,1,2),(0,2,2),(0,3,2)],4),
  ([(0,1,2),(0,2,2),(1,3,2)],36),
  ([(0,1,2),(0,2,4)],12),
  ([(0,1,2),(1,2,1),(1,3,1),(2,4,1),(3,4,1)],8),
  ([(0,1,2),(1,2,2),(1,3,2)],12),
  ([(0,1,2),(1,2,2),(2,3,2)],36), ([(0,1,2),(1,2,4)],12),
  ([(0,1,4),(1,2,2)],12), ([(0,1,6)],4)]

theorem square_steps : counts 4 four=true ∧ counts 6 six=true := by native_decide

structure Cell where
  mask : Nat
  occ : Nat
  split : List Nat
  step : List Nat
  deriving Inhabited

def indices (g : Graph) (k : Nat) : List Nat := Id.run do
  let mut n := k
  let mut ds := []
  for e in g do
    ds := (n%(e.2.2+1))::ds
    n := n/(e.2.2+1)
  return ds.reverse

def cells (g : Graph) : Array Cell := Id.run do
  let size := (g.map fun e => e.2.2+1).prod
  let digits := ((List.range size).map (indices g)).toArray
  return ((List.range size).map (fun k =>
    let ds := digits[k]!
    let mask := (g.zip ds).foldl (fun m p => if p.2%2=1 then
      m ^^^ (2^p.1.1) ^^^ (2^p.1.2.1) else m) 0
    let split := (List.range (k+1)).filter fun s =>
      ((digits[s]!).zip ds).all (fun p => p.1≤p.2)
    let step := split.filter (fun s => (digits[s]!).all (fun e => e≤1))
    (⟨mask,((List.range 7).filter mask.testBit).length,split,step⟩ : Cell))).toArray

abbrev Series := Array Rat
def build (N : Nat) (f : Nat → Rat) : Series := ((List.range N).map f).toArray
def mul (cs : Array Cell) (a b : Series) := build cs.size fun k =>
  ((cs[k]!.split).map fun s => a[s]!*b[k-s]!).sum

def coefficient (g : Graph) (v : Rat) : Rat := Id.run do
  let cs := cells g
  let w := build cs.size fun k => v^cs[k]!.occ
  let odd := build cs.size fun k =>
    let m := cs[k]!.mask ^^^ 1
    v^((List.range 7).filter m.testBit).length
  let mut r : Series := #[1]
  let mut lam : Series := #[1]
  for k in [1:cs.size] do
    let base := (((cs[k]!.step).filter (·!=0)).map fun s => w[k-s]!*r[k-s]!).sum
    if cs[k]!.mask=0 then
      r := r.push 0
      lam := lam.push base
    else
      let low := (((cs[k]!.split).filter fun s => 0<s && s<k).map fun s => lam[s]!*r[k-s]!).sum
      r := r.push ((base-low)/(1-w[k]!))
      lam := lam.push 0
  let left := build cs.size fun k => w[k]!*r[k]!
  let moment := fun (f : Series) => build cs.size fun k =>
    if cs[k]!.mask=0 then ((cs[k]!.split).map fun s => left[s]!*f[k-s]!).sum else 0
  let trans := fun (d f : Series) => build cs.size fun k =>
    ((cs[k]!.step).map fun s => d[k-s]!*f[k-s]!).sum
  let norm := moment r
  let a := trans odd r
  let b := trans odd a
  let m1 := moment a
  let m2 := moment b
  let m3 := moment (trans odd b)
  let m4 := moment (trans odd (trans w a))
  let lam2 := mul cs lam lam
  let t1 := mul cs m4 (mul cs norm lam)
  let t2 := mul cs (mul cs m1 m1) lam2
  let t3 := mul cs m2 m2
  let t4 := mul cs m1 m3
  let den := mul cs (mul cs norm norm) (mul cs lam2 lam2)
  let mut value : Series := #[]
  for k in [:cs.size] do
    let rest := (((cs[k]!.split).filter (·!=0)).map fun s => den[s]!*value[k-s]!).sum
    value := value.push (t1[k]!-t2[k]!+t3[k]!-t4[k]!-rest)
  return value[cs.size-1]!

def actual (gs : List (Graph × Nat)) (v : Rat) : Rat :=
  (gs.map (fun g => (g.2:Rat)*coefficient g.1 v)).sum
def proposed (v : Rat) := 96*v^4*(3*v^6+v^4+6*v^2+9)/(1-v^4)

def localSix (v : Rat) : List Rat :=
  [16*v^4*(2*v^2+3)/(1-v^2),0,0,0,0,4*v^4*(v^2+3)/(1-v^2),
   24*v^6*(2*v^4+v^2-2)/((1-v^2)*(1+v^2)),4*v^4*(3-v^2)/(1-v^2),
   4*v^4*(2*v^4-5*v^2-1)/(1-v^2),0,0,0,0,0,0]

theorem classwise : ([1/3,1/2,109/500] : List Rat).all (fun v =>
    (six.map (fun e => coefficient e.1 v)) == localSix v)=true := by native_decide

/-- All denominators divide D^6 for D=(1-v²)(1-v⁴)(1-v⁶).
    The cleared numerator has degree ≤168, as bounded in the accompanying proof. -/
theorem all_nodes : (List.range 169).all (fun n =>
    let v : Rat := (n+2:Nat)
    (six.map (fun e => coefficient e.1 v)) == localSix v)=true := by native_decide

theorem enough_nodes (p : Polynomial ℚ) (deg : p.natDegree≤168)
    (zeros : ∀ i : Fin 169, p.eval ((i.val:ℚ)+2)=0) : p=0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f:=fun i : Fin 169 => (i.val:ℚ)+2) _ zeros
  · simpa using Nat.lt_succ_of_le deg
  · intro i j h
    apply Fin.ext
    have hh : (i.val:ℚ)=(j.val:ℚ) := add_right_cancel h
    exact_mod_cast hh

theorem true_at_rationals : actual four (1/3)=64/243 ∧ actual six (1/3)=4706/405
    ∧ actual four (1/2)=9/8 ∧ actual six (1/2)=679/10
    ∧ actual six (109/500)=proposed (109/500) := by native_decide

theorem collect (v : ℝ) (h : 1-v^2≠0) (h'' : 1-v^4≠0) :
    8*(16*v^4*(2*v^2+3)/(1-v^2)) +
    8*(4*v^4*(v^2+3)/(1-v^2)) +
    4*(24*v^6*(2*v^4+v^2-2)/((1-v^2)*(1+v^2))) +
    36*(4*v^4*(3-v^2)/(1-v^2)) +
    12*(4*v^4*(2*v^4-5*v^2-1)/(1-v^2)) =
    96*v^4*(3*v^6+v^4+6*v^2+9)/(1-v^4) := by
  field_simp
  ring

#print axioms square_steps
#print axioms true_at_rationals
#print axioms classwise
#print axioms all_nodes
#print axioms enough_nodes
#print axioms collect
end BulkPortSix146
