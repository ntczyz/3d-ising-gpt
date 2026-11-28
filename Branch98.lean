import Root97
namespace Branch98
elab "tubeFour" : term => do
  let dir := (System.FilePath.mk (← Lean.MonadLog.getFileName)).parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (dir / "Tube4x2-97.csv"))
elab "tubeFive" : term => do
  let dir := (System.FilePath.mk (← Lean.MonadLog.getFileName)).parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (dir / "Tube5x2-97.csv"))

abbrev Poly := List Nat
def trim (f : Poly) := (f.reverse.dropWhile (· == 0)).reverse
def monic (p : Nat) (f : Poly) :=
  if f.isEmpty then [] else f.map fun c => c*(f.getLast!^(p-2)%p)%p
def subtractMultiple (p : Nat) (f g : Poly) :=
  let shift := f.length-g.length
  let a := f.getLast!
  trim ((List.range f.length).map fun i =>
    (f[i]!+p-(if i<shift then 0 else a*g[i-shift]!%p))%p)
def remPoly (p : Nat) (f g : Poly) :=
  (List.range f.length).foldl (fun a _ =>
    if a.length<g.length then a else subtractMultiple p a g) f
def gcd (p : Nat) (f g : Poly) := Id.run do
  let mut a := monic p (trim f)
  let mut b := monic p (trim g)
  for _ in [0:f.length+g.length+1] do
    if b.isEmpty then return a
    let r := remPoly p a b
    a := b
    b := monic p r
  return []
def deriv (p : Nat) (f : Poly) :=
  (List.range (f.length-1)).map fun i => (i+1)*f[i+1]!%p
def evalAt (p y : Nat) (f : Poly) := f.reverse.foldl (fun s c => (s*y+c)%p) 0
def terms (raw : String) := ((raw.trim.splitOn "\n").drop 1).map fun row =>
  let l := row.trim.splitOn ","
  (l[0]!.toNat!,l[1]!.toNat!,l[2]!.toInt!)

def specialize (raw : String) (d p q : Nat) (differentiate : Bool) : Poly := Id.run do
  let t := q*q%p
  let mut acc := Array.mkArray (d+1) 0
  for (i,j,c) in terms raw do
    let v := if differentiate then i*(t^(i-1)%p) else t^i%p
    acc := acc.set! j ((acc[j]!+(c%(p:ℤ)).toNat*v)%p)
  return acc.toList

def branch (raw : String) (d p q y slope : Nat) :=
  let f := specialize raw d p q false
  let fy := deriv p f
  (q%p != 0) && (trim f).length == d+1 &&
    gcd p f fy == [p-y,1] && evalAt p y (deriv p fy) != 0 &&
    evalAt p y (specialize raw d p q true) == slope && slope != 0

-- Synthetic division by Y-y of a monic polynomial, checking the remainder.
def quotient (p y : Nat) (f : Poly) :=
  (f.reverse.foldl (fun (acc : Poly) c =>
    ((acc.headD 0*y+c)%p)::acc) []).tail!

def cycle (raw : String) (d p q y : Nat) (indices : List Nat) : Bool := Id.run do
  let f := monic p (specialize raw d p q false)
  if f.length != d+1 || evalAt p y f != 0 then return false
  let g := quotient p y f
  if g.length != d || g.getLast! != 1 || evalAt p y g == 0 then return false
  let k := d-1
  if 2*k*p*p≥Root97.B then return false
  let packed := Root97.pack ((g.take k).map fun t => (p-t)%p)
  let op := Root97.mul p k packed
  let mut h := Root97.B
  for i in [1:k+1] do
    let mut w := 1
    for j in (List.range p.log2.succ).reverse do
      w := op w w
      if p.testBit j then w := op w h
    h := w
    if indices.contains i then
      let diff := (List.range k).map fun j =>
        (Root97.digit h j + p - (if j==1 then 1 else 0))%p
      if gcd p g diff != [1] then return false
  return h==Root97.B

theorem simple_branches :
    Nat.Prime 29 ∧ Nat.Prime 43 ∧
    branch tubeFour 16 29 5 24 20 = true ∧
    branch tubeFive 32 43 6 2 41 = true := by native_decide

theorem long_cycles :
    Nat.Prime 37 ∧ Nat.Prime 43 ∧
    cycle tubeFour 16 37 4 17 [3,5] = true ∧
    cycle tubeFive 32 43 15 13 [1] = true := by native_decide
end Branch98
