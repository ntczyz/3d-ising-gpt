import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
namespace Pair32
abbrev Vec := Array Nat
abbrev Mat := Array Vec
def idx (n : Nat) := List.range n
def tab (n : Nat) (f : Nat → Nat) : Vec := ((idx n).map f).toArray
def dif (w x y : Nat) := ((idx (2*w)).filter (x ^^^ y).testBit).length
def hor (w x : Nat) := ((idx w).filter (fun i => x.testBit (2*i) != x.testBit (2*i+1))).length +
  ((idx (2*(w-1))).filter (fun i => x.testBit i != x.testBit (i+2))).length
def transf (w x : Nat) (s r : Bool) := ((idx (2*w)).map fun i =>
  if x.testBit ((if r then w-1-i/2 else i/2)*2 + (if s then 1-i%2 else i%2))
  then 2^i else 0).sum
def canon (w x : Nat) := ([false,true].bind fun s => [false,true].bind fun r =>
  let y := transf w x s r
  [y,4^w-1-y]).foldl min (4^w)
def orbitMat (w p : Nat) : Mat := Id.run do
  let states := idx (4^w)
  let keys := tab (4^w) (canon w)
  let reps := states.filter fun x => keys[x]! == x
  let cls := reps.map fun r => states.filter fun x => keys[x]! == r
  return (reps.map fun y => (cls.map (fun xs =>
    (xs.foldl (fun a x => a+2^(5*w-2-(hor w x+dif w x y))) 0)%p)).toArray).toArray
-- Leading-to-trailing characteristic coefficients, adding a row and column to
-- the trailing principal block by the division-free Berkowitz convolution.
def neg (p x : Nat) := (p-x%p)%p
def charpoly (m : Mat) (p : Nat) : Vec := Id.run do
  let n := m.size
  let mut coeff := #[1]
  for d in idx n do
    let k := n-d-1
    let mut seq := #[1,neg p m[k]![k]!]
    let mut v := tab d (fun i => m[k+1+i]![k]!)
    for _ in idx d do
      seq := seq.push (neg p ((idx d).foldl (fun a i => a+m[k]![k+1+i]!*v[i]!) 0))
      v := tab d (fun i => ((idx d).foldl (fun a j => a+m[k+1+i]![k+1+j]!*v[j]!) 0)%p)
    coeff := tab (d+2) (fun i => ((idx (i+1)).foldl
      (fun a j => a+seq[j]!*(coeff[i-j]?.getD 0)) 0)%p)
  return coeff
def small : Vec := #[7,8,6,5,0,4,11]
def large : Vec := #[34,41,3,36,3,6,6,1,26,42,11,1,38,3,40,7,3,40,15,18]
-- Build z^d P(z+C/z), then restore prescribed central roots.
def pairedChar (w p f : Nat) (poly : Vec) : Vec := Id.run do
  let d := poly.size
  let c := 2^(3*w-2)*3^(2*w)
  let mut raw := tab (2*d+1) (fun _ => 0)
  for k in idx (d+1) do
    for j in idx (k+1) do
      let a := poly[k]?.getD 1
      let i := d+k-2*j
      raw := raw.set! i ((raw[i]!+a*Nat.choose k j*(c%p)^j)%p)
  for _ in idx f do
    raw := tab (raw.size+1) (fun i =>
      ((if i=0 then 0 else raw[i-1]!) + neg p (2592*(raw[i]?.getD 0)))%p)
  return raw.toList.reverse.toArray
theorem direct7 : charpoly (orbitMat 3 13) 13 = pairedChar 3 13 0 small := by native_decide
theorem direct20 : charpoly (orbitMat 4 43) 43 = pairedChar 4 43 4 large := by native_decide
def var (d : Nat) := tab d (fun i => if i=1 then 1 else 0)
def one (d : Nat) := tab d (fun i => if i=0 then 1 else 0)
def mul (p : Nat) (f a b : Vec) : Vec := Id.run do
  let d := f.size
  let mut v := tab d (fun _ => 0)
  let mut row := a
  for j in idx d do
    v := tab d (fun i => (v[i]!+row[i]!*b[j]!)%p)
    row := tab d (fun i => ((if i=0 then 0 else row[i-1]!) + neg p (row[d-1]!*f[i]!))%p)
  return v
def frob (p : Nat) (f : Vec) (n : Nat) :=
  (idx n).foldl (fun a _ => (idx p).foldl (fun b _ => mul p f a b) (one f.size)) (var f.size)
def coprimeCert (p : Nat) (f : Vec) (k : Nat) (inv : Vec) :=
  let g := frob p f k
  mul p f (tab f.size (fun i => (g[i]!+neg p (var f.size)[i]!)%p)) inv == one f.size
theorem rabin7 : frob 13 small 7 = var 7 ∧
    coprimeCert 13 small 1 #[12,12,11,4,0,12,12] = true := by native_decide
theorem rabin20 : frob 43 large 20 = var 20 ∧
    coprimeCert 43 large 4 #[31,11,15,42,12,26,36,39,31,11,31,0,32,25,15,25,22,22,10,21] = true ∧
    coprimeCert 43 large 10 #[0,27,20,14,16,25,36,29,41,7,12,39,24,9,4,42,19,35,7,11] = true := by native_decide
def cheb (x c : ℝ) : Nat → ℝ
  | 0 => 2
  | 1 => x
  | n+2 => x*cheb x c (n+1) - c*cheb x c n
theorem pair_trace (a b : ℝ) : ∀ n : Nat, cheb (a+b) (a*b) n=a^n+b^n
  | 0 => by norm_num [cheb]
  | 1 => by simp [cheb]
  | n+2 => by rw [cheb,pair_trace a b (n+1),pair_trace a b n]; ring
-- Entire first trace polynomial, encoded in base 4096 (every coefficient ≤2048).
def twist (w x : Nat) (s r f : Bool) :=
  let y := transf w x s r
  if f then 4^w-1-y else y
def base := 4096
def directTwist (w : Nat) (s r f : Bool) :=
  ((idx (4^w)).map fun x => base^(hor w x+dif w x (twist w x s r f))).sum
def rung1 (a : Nat) := (hor 1 a)
def g (a b : Nat) := base^(dif 1 a b)
def d1 (s f : Bool) (a : Nat) := base^(rung1 a+dif 1 a (twist 1 a s false f))
def d2 (s f : Bool) (a b : Nat) :=
  base^(rung1 a+rung1 b+dif 1 a (twist 1 b s false f)+dif 1 b (twist 1 a s false f))
def rowTrace (s f : Bool) : Nat → Nat → Nat
  | 0,a => d1 s f a
  | n+1,a => d1 s f a*((idx 4).map (fun b => rowTrace s f n b*g b a)).sum
def pairWave (s f : Bool) : Nat → Nat → Nat → Nat
  | 0,a,b => d2 s f a b
  | n+1,a,b => d2 s f a b*((idx 4).map (fun c =>
      ((idx 4).map (fun z => pairWave s f n c z*g c a*g z b)).sum)).sum
def foldedTwist (w : Nat) (s r f : Bool) :=
  if !r then ((idx 4).map (rowTrace s f (w-1))).sum else
    ((idx 4).map fun a => ((idx 4).map fun b =>
      pairWave s f (w/2-1) a b * (if w%2=0 then g a b else
        ((idx 4).map (fun z => d1 s f z*g z a*g z b)).sum)).sum).sum
theorem first_trace_polynomials :
    ∀ (s r f : Bool), directTwist 3 s r f = foldedTwist 3 s r f ∧
      directTwist 4 s r f = foldedTwist 4 s r f := by native_decide
end Pair32


