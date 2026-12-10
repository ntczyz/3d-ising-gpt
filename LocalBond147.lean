import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace LocalBond147

-- Square coordinates in [-4,5] x [-4,4]. All endpoints used in the
-- enumeration are at least two sites away from its boundary.
abbrev PairSite := Nat × Nat
def gap1 (p q : Nat) := max p q - min p q
def gap (p q : Nat) := gap1 (p%10) (q%10) + gap1 (p/10) (q/10)
def cost (p q : PairSite) := min (gap p.1 q.1 + gap p.2 q.2) (gap p.1 q.2 + gap p.2 q.1)
def base : PairSite := (44,45)
def basis : List PairSite := (List.range 90).bind fun p =>
  ((List.range 90).filter fun q => p<q && cost (p,q) base ≤ 2).map (p,·)
def hood (p : Nat) : List Nat := (if p%10>0 then [p-1] else []) ++
  (if p%10<9 then [p+1] else []) ++ (if p≥10 then [p-10] else []) ++
  (if p<80 then [p+10] else [])
def edge (p q : Nat) := 1 <<< (90*(min p q)+max p q)

-- Return actual undirected edge masks of self-avoiding paths.
def routes (p q : Nat) (seen : List Nat) : Nat → List Nat
  | 0 => if p=q then [0] else []
  | k+1 => if p=q || gap p q>k+1 then [] else
      ((hood p).filter fun w => !(seen.contains w)).bind fun w =>
        (routes w q (w::seen) k).map (fun mask => mask ||| edge p w)

def links (a b c d k : Nat) : List Nat := (List.range (k+1)).bind fun j =>
  (routes a b [a] j).bind fun x =>
    ((routes c d [c] (k-j)).filter fun y => x &&& y == 0).map fun y => x ||| y

def count (s : List Nat) (k : Nat) : Int :=
  match s with
  | [] => if k=0 then 1 else 0
  | [a,b] => (routes a b [a] k).length
  | [a,b,c,d] => ((links a b c d k ++ links a c b d k ++ links a d b c k).eraseDups).length
  | _ => 0

def insertion (p q : PairSite) (k : Nat) : Int :=
  let l := [p.1,p.2]
  let r := [q.1,q.2]
  let sources := l.filter (fun x => !(r.contains x)) ++ r.filter (fun x => !(l.contains x))
  count sources k -
    (List.range (k+1)).foldl (fun a j => a+count l j*count r (k-j)) 0

-- K-I has zero constant coefficient. Words below are the possible ways
-- to place four selected planar edges in distinct height layers.
def wordValues : List Int := Id.run do
  let sites := basis.toArray
  let N := sites.size
  let mut table := #[]
  for k in List.range 5 do
    let mut mat := #[]
    for p in sites do
      for q in sites do
        mat := mat.push (insertion p q k)
    table := table.push mat
  let mut answer := []
  for word in [[2],[1,1],[4],[1,3],[3,1],[2,2],[1,1,2],[1,2,1],[2,1,1],[1,1,1,1]] do
    let mut v := sites.map (fun p => if p=base then (1:Int) else 0)
    for k in word do
      let mut w := Array.mkArray N (0 : Int)
      for i in List.range N do
        if v[i]! != 0 then
          for j in List.range N do
            w := w.set! j (w[j]!+v[i]!*table[k]![i*N+j]!)
      v := w
    for i in List.range N do
      if sites[i]! = base then answer := answer ++ [v[i]!]
  return answer

theorem plane_graphs : basis.length=32 ∧
    wordValues=[-1,6,-4,2,2,36,42,42,42,112] := by native_decide

def marked : Nat → List PairSite
  | 0 => [base]
  | k+1 => (marked k).bind (fun (p,q) =>
      ((hood p).filter (· != q)).map (·,q) ++ ((hood q).filter (· != p)).map (p,·))
def counters (k : Nat) := let p := marked k
  ((p.filter (· == base)).length, (p.filter (· == (45,44))).length,
   (p.filter (fun (a,b) => b==a+1 && a/10==b/10)).length,
   (p.filter (fun (a,b) => a==b+1 && a/10==b/10)).length)
theorem momentum_comparison : counters 2=(6,0,12,0) ∧ counters 4=(104,8,352,32) :=
  by native_decide

-- The interior u-weighted interval sum increases by the last geometric
-- column. Boundary intervals extending outside [0,n] are added separately.
theorem interval_sum (u q : ℝ) (hq : q*(1-u)=u) (f : Nat → ℝ)
    (zero : f 0=0) (step : ∀ n, f (n+1)=f n+q*(1-u^(n+1))) (n : Nat) :
    f n=n*q-q^2*(1-u^n) := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [step,ih,pow_succ, Nat.cast_succ]
    linear_combination (q*u^n)*hq

theorem outside_edge (n uPower q placements : ℝ) :
    (placements+2*n*q+q^2)-
    ((n*q-q^2*(1-uPower))+2*q^2*(1-uPower)+q^2*uPower)=placements+n*q := by ring

theorem transverse_two (n q : ℝ) :
    6*((n+1)*n/2+n*q)-(1+2*q)^2-n*(1+2*q)=
    (n+1)*(3*n-1)+4*(n-1)*q-4*q^2 := by ring

theorem eight_insertions (n c₂ c₃ c₄ : ℤ) :
    4*(n-1) - 4*(n+1) + (2+2+36)*c₂ + (42+42+42)*c₃ +112*c₄ =
    -8+40*c₂+126*c₃+112*c₄ := by ring

#print axioms plane_graphs
#print axioms momentum_comparison
#print axioms interval_sum
#print axioms outside_edge
#print axioms transverse_two
#print axioms eight_insertions
end LocalBond147
