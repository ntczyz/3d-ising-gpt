import Factor95
import Lean
namespace Root97

elab "factorData" : term => do
  let dir := (System.FilePath.mk (← Lean.MonadLog.getFileName)).parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (dir / "Root97.csv"))
elab "inverseData" : term => do
  let dir := (System.FilePath.mk (← Lean.MonadLog.getFileName)).parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (dir / "Inverse97.csv"))

def rows (s : String) := ((s.trim.splitOn "\n").map fun t => (t.trim.splitOn " ").map String.toNat!)
def B := 2^32
def pack (a : List Nat) := a.foldr (fun t z => t+B*z) 0
def digit (a i : Nat) := (a >>> (32*i)) % B

-- Base B exceeds the largest unreduced convolution digit, including all
-- monic long-division additions. High digits already processed are ignored.
def mul (p d qneg a b : Nat) : Nat := Id.run do
  let mut w := a*b
  for j in (List.range (d-1)).reverse do
    w := w + (((digit w (j+d) % p)*qneg) <<< (32*j))
  return pack ((List.range d).map fun j => digit w j % p)

def check (n p d : Nat) (f : List Nat) (targets : List Nat) : Bool := Id.run do
  if f.length != d+1 || f.getLast! != 1 || !(f.all (·<p)) || 2*d*p*p≥B then return false
  let ns := pack ((f.take d).map (fun t => (p-t)%p))
  let op := mul p d ns
  let ws := rows inverseData
  let mut h := B
  for k in List.range d do
    let mut t := 1
    for j in (List.range p.log2.succ).reverse do
      t := op t t
      if p.testBit j then t := op t h
    h := t
    if targets.contains (k+1) then
      let some row := ws.find? (fun l => l.take 2 == [n,k+1]) | return false
      let inv := row.drop 2
      if inv.length != d || !(inv.all (·<p)) then return false
      let diff := pack ((List.range d).map fun j =>
        (digit h j + p - (if j==1 then 1 else 0))%p)
      if op diff (pack inv) != 1 then return false
  return h==B

def confirm (n p d : Nat) (targets : List Nat) : Bool :=
  match (rows factorData).find? (fun l => l.take 2==[n,p]) with
  | none => false
  | some l => check n p d (l.drop 2) targets

theorem modular_certificates :
    Nat.Prime 43 ∧ Nat.Prime 53 ∧ Nat.Prime 241 ∧ Nat.Prime 193 ∧ Nat.Prime 163 ∧
    confirm 2 43 4 [2]=true ∧ confirm 3 53 7 [1]=true ∧
    confirm 4 241 16 [8]=true ∧ confirm 5 43 32 [16]=true ∧
    confirm 6 193 84 [42,28,12]=true ∧ confirm 7 163 212 [106,4]=true := by native_decide
end Root97
