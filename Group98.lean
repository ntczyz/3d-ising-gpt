import Root97

namespace Group98
open Root97

elab "groupRows" : term => do
  let dir := (System.FilePath.mk (← Lean.MonadLog.getFileName)).parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (dir / "Group98.csv"))
elab "integerPolys" : term => do
  let dir := (System.FilePath.mk (← Lean.MonadLog.getFileName)).parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (dir / "Perron97.txt"))

def original (n p : Nat) : List Nat :=
  let blocks := String.splitOn integerPolys "n="
  let ls := ((blocks.get! (n-1)).trim.splitOn "\n").drop 1
  ls.map fun s => (s.trim.toInt! % (p : Int)).toNat

def primeCycle (n p d r : Nat) : Bool := Id.run do
  let records := rows groupRows
  let get := fun i => ((records.find? (fun l => l.take 3 == [n,p,i])).getD []).drop 3
  let f := get 0
  let g := get 1
  let h := get 2
  let u := get 3
  let v := get 4
  if f != original n p || f.length != d+1 || g.length != r+1 ||
      h.length != d-r+1 || u.length > r || v.length > d ||
      f.getLast! != 1 || g.getLast! != 1 || h.getLast! != 1 ||
      !([f,g,h,u,v].all (fun l => l.all (·<p))) || 2*(d+1)*p*p ≥ B then return false
  let gh := pack g * pack h
  if !((List.range (d+1)).all (fun j => digit gh j % p == f.get! j)) then return false
  let neg := fun (l : List Nat) (k : Nat) => pack ((l.take k).map (fun t => (p-t)%p))
  let df := pack ((List.range d).map (fun j => (j+1)*f.get! (j+1)%p))
  if mul p d (neg f d) df (pack v) != 1 then return false
  let op := mul p r (neg g r)
  let mut a := B
  for k in List.range r do
    let mut t := 1
    for j in (List.range p.log2.succ).reverse do
      t := op t t
      if p.testBit j then t := op t a
    a := t
    if k == 0 then
      let diff := pack ((List.range r).map fun j => (digit a j+p-(if j==1 then 1 else 0))%p)
      if op diff (pack u) != 1 then return false
  return a == B

theorem cycle_certificates :
    Nat.Prime 23 ∧ Nat.Prime 19 ∧ Nat.Prime 29 ∧ Nat.Prime 59 ∧
    Nat.Prime 13 ∧ Nat.Prime 67 ∧ Nat.Prime 149 ∧
    primeCycle 4 23 16 13 ∧ primeCycle 5 19 32 29 ∧
    primeCycle 6 29 84 67 ∧ primeCycle 7 59 212 149 := by native_decide
end Group98
