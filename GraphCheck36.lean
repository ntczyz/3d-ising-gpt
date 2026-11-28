import GraphRead36
import Numerator36
import Bands34
namespace GraphCheck36
open GraphRead36
def y : Int := 2^768
def x := y*y
def tab {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn (fun i : Fin n => f i.val)
def sample (g : G) : Array Int := Id.run do
  let mut a:=tab g.rows.size fun i => if i=g.target then (1:Int) else 0
  let mut v:=#[a[0]!]
  for _ in List.range 58 do
    let t:=a.map (fun c => c*y)
    let tt:=t.map (fun c => c*y)
    a:=g.rows.map fun r => r.codes.foldl (fun acc e =>
      let j:=dest e
      let b:=match grade e with
      | 0 => a[j]!
      | 1 => t[j]!
      | _ => tt[j]!
      let c:=coeff e
      if c=1 then acc+b else if c= -1 then acc-b else acc+c*b) 0
    v:=v.push a[0]!
  return v
def mul (a b : List Int) : List Int :=
  (List.range (a.length+b.length-1)).map fun i =>
    ((List.range (i+1)).map fun j => a.getD j 0*b.getD (i-j) 0).sum
def specD (x : Int) := [1,-(1+2*x),-(x+2*x^2),x^3]
def specQ (x : Int) := mul (mul (specD x) (specD x)) (mul (specD x) [1,-x])
def eval (b : Int) (p : Array Int) := p.foldr (fun c a => c+b*a) 0
def audit : Bool := Id.run do
  let mut total:=Array.mkArray 59 (0:Int)
  let mut size:=0
  let mut mag:=0
  for g in graphs do
    size:=size+g.rows.size
    mag:=mag+g.factor.natAbs
    if g.target≥g.rows.size || g.offset.natAbs>2 then return false
    if !(g.rows.all fun r => r.level≤8 && r.codes.all (fun e => dest e<g.rows.size) &&
       (r.codes.foldl (fun n e => n+(coeff e).natAbs) 0)≤943) then return false
    let v:=sample g
    let f:=g.factor*y^(2-g.offset).toNat
    total:=tab 59 fun i => total[i]!+f*v[i]!
  let q:=specQ x
  let agrees:=(List.range 59).all fun i =>
    let r:=((List.range (min (i+1) q.length)).map fun j => q[j]!*total[i-j]!).sum
    r == x*eval x (Numerator36.numerator.getD i #[])
  return graphs.size==148 && size==59225 && agrees &&
    (mag*943^58*1024+10000 < 2^767)
set_option maxRecDepth 100000 in
theorem physical_graph_moments : audit=true := by native_decide

-- Unique centered digits. This proof is independent of the graph enumeration.
theorem unpack (b : ℤ) (bp : 0<b) (p : List ℤ)
    (bd : ∀ c∈p, |c|<b) (zero : p.foldr (fun c a => c+b*a) 0=0) : ∀ c∈p,c=0 := by
  induction p with
  | nil => simp
  | cons a tail ih =>
    let u:=tail.foldr (fun c r => c+b*r) 0
    change a+b*u=0 at zero
    have eq : a=b*(-u) := by rw [mul_neg]; linarith
    have az := Int.eq_zero_of_abs_lt_dvd (show b∣a from ⟨-u,eq⟩)
      (bd a (List.mem_cons_self _ _))
    rw [az,zero_add] at zero
    have uz : u=0 := (mul_eq_zero.mp zero).resolve_left (ne_of_gt bp)
    intro c hc
    rcases List.mem_cons.mp hc with h|h
    · simpa [h] using az
    · exact ih (fun z hz => bd z (List.mem_cons_of_mem _ hz)) uz c h
end GraphCheck36
