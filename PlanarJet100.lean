import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
namespace PlanarJet100
inductive Cut | one | three | five deriving DecidableEq, Repr
def extra : Cut → Nat | .one => 0 | .three => 1 | .five => 2
theorem tally (l : List Cut) : (l.map extra).sum=l.count .three+2*l.count .five := by
 induction l with
 | nil => simp
 | cons a l ih => cases a <;> simp [extra,List.count_cons,ih] <;> omega
theorem all_patterns (l : List Cut) (h : (l.map extra).sum=2) :
 (l.count .three=2 ∧ l.count .five=0) ∨ (l.count .three=0 ∧ l.count .five=1) := by
 rw [tally] at h; omega
abbrev V := Array Int
abbrev Jet := Array V
def tab {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn (fun i : Fin n => f i.val)
def val (a : Jet) (k s : Nat) := (a[k]!)[s]!
def cfg := List.range 64
def size (s : Nat) := ((List.range 6).filter fun i => s.testBit i).length
def sign (s m : Nat) : Int := if size (s &&& m)%2=0 then 1 else -1
def layer (s : Nat) := (([3,12,48,5,10,20,40] : List Nat).enum.map fun (j,e) => 8+(j+1:Int)*sign s e).prod
def masks (k : Nat) := cfg.filter fun s => size s=k
def odds := masks 1 ++ masks 3 ++ masks 5
def p := tab 64 layer
def cc := tab 64 fun m => (cfg.map fun s => p[s]! *sign s m).sum
def sCoef := ((masks 2).map fun s => cc[s]! ^2).sum
def tr := tab 64 fun s => ((masks 2).map fun t => cc[s ^^^ t]! *cc[t]!).sum
def aCoef := cc[0]! *((masks 2).map fun s => cc[s]! *tr[s]!).sum
def ellCoef := aCoef-sCoef^2+cc[0]! ^2*((masks 4).map fun s => cc[s]! ^2).sum
def vacuum (k r : Nat) : Int :=
 let q:=cc[0]!
 if k=0 then (if r=0 then 1 else 0)
 else if k=1 then (if size r=2 then q*cc[r]! else 0)
 else if size r=2 then q^2*tr[r]! -q*sCoef*cc[r]!
 else if size r=4 then q^3*cc[r]! else 0
def caps (i : Nat) := tab 3 fun k => tab 64 fun s =>
 (cfg.map fun r => vacuum k r *cc[i ^^^ r ^^^ s]!).sum
def advance (h : Jet) := tab 3 fun k => tab 64 fun s =>
 (odds.map fun r => val h k r * cc[r ^^^ s]!).sum
def cross (h : Jet) := tab 3 fun k => tab 64 fun s =>
 let a:=size s/2
 if size s%2=1 ∧ a≤k then val h (k-a) s *cc[0]! ^(2*a) else 0

def predict (d i j : Nat) := Id.run do
 let mut h:=caps i
 for _ in List.range (d-1) do h:=advance (cross h)
 let f:=cross h
 let g:=caps j
 let n:=tab 3 fun k => ((List.range (k+1)).map fun l =>
   (odds.map fun s => val f (k-l) s *val g l s).sum).sum
 let d1:=(d+2:Int)*sCoef
 let d2:=(d+2:Int)*ellCoef+aCoef+((d*(d-1)/2+2*d:Nat):Int)*sCoef^2
 return #[n[0]!,n[1]! - d1*n[0]!,n[2]! - d1*n[1]! +(d1^2-d2)*n[0]!]

-- Physical 6-spin transfer in the spin basis, itself independent of the planar source construction.
def pairGate (a : Jet) (bit : Nat) (k s : Nat) :=
 let r:=s ^^^ (2^bit)
 val a k s+val a k r+(if k=0 then 0 else val a (k-1) s-val a (k-1) r)
def physical (d i j : Nat) : V := Id.run do
 let cap:=d+4
 let mut v:=tab (cap+1) fun k => if k=0 then p else Array.mkArray 64 (0:Int)
 for h in List.range (d+4) do
  for bit in List.range 6 do
   v:=tab (cap+1) fun k => tab 64 (pairGate v bit k)
  let m:=if h+1=2 then i else if h+1=d+2 then j else 0
  let old:=v
  v:=tab (cap+1) fun k => tab 64 fun s => val old k s *p[s]! *sign s m
 return v.map fun row => row.toList.sum

def compare (d : Nat) := Id.run do
 let den:=physical d 0 0
 let q:=cc[0]!
 return den[0]! == q^(d+5) && ([(1,1),(1,32),(2,4)] : List (Nat × Nat)).all fun (i,j) =>
  let n:=physical d i j
  let a:=predict d i j
  n[d]! == a[0]! *q^4 &&
  n[d+2]! *den[0]! - n[d]! *den[2]! == q^2*a[1]! *den[0]! &&
  n[d+4]! *den[0]! ^2 - n[d+2]! *den[2]! *den[0]! + n[d]! *(den[2]! ^2-den[0]! *den[4]!) ==
    a[2]! *den[0]! ^2
theorem cubic_stacks : [1,2,3].all compare = true := by native_decide

def one_pattern (l : List Nat) (i j : Nat) : Int := Id.run do
 let mut v:=tab 64 fun s => if size s=l.head! then cc[i ^^^ s]! else 0
 for k in l.tail! do
  let old:=v
  v:=tab 64 fun t => if size t=k then (odds.map fun s => old[s]! *cc[s ^^^ t]!).sum else 0
 return (odds.map fun s => v[s]! *cc[j ^^^ s]!).sum
theorem single_five : one_pattern [5] 1 1*1254505561=1617132484*cc[0]! ^2 := by native_decide
theorem adjacent_three : one_pattern [3,3] 1 1*710933319440944=25998384037480819*cc[0]! ^3 := by native_decide
theorem separated_three :
 one_pattern [3,1,3] 1 1*402888755860460728576=34867715522438521400789*cc[0]! ^4 := by native_decide
-- If H is the inverse of the high diagonal block, substitution removes high variables
-- without changing matrix order. Symbols lie in a ring, for instance padded matrix blocks.
theorem schur_substitute {R : Type*} [Ring R] (A B C H X Y F G : R)
    (low : A*X+B*Y=F) (high : Y=H*(G-C*X)) :
    (A-B*H*C)*X=F-B*H*G := by
 rw [←low,high]
 simp only [mul_sub,sub_mul,mul_assoc]
 abel
-- For D=w P+w² Q, the candidate D(λI−sAD)⁻¹ has linear coefficient P.
-- Its quadratic coefficient is the one-five term Q, a vacuum normalization, and an adjacent-three term.
theorem high_inverse_quadratic {R : Type*} [Ring R] (P Q L K : R) :
 (Q-P*L+P*K*P)+P*(L-K*P)=Q := by
 simp only [mul_sub,mul_assoc]
 abel
end PlanarJet100


