import Physical97
namespace Radical97
elab "septicData" : term => do
  let dir := (System.FilePath.mk (← Lean.MonadLog.getFileName)).parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (dir / "Tube3x2-97.csv"))

def terms := (((septicData : String).trim.splitOn "\n").drop 1).map fun row =>
  let l := row.trim.splitOn ","
  (l[0]!.toNat!,l[1]!.toNat!,l[2]!.toInt!)

def coeffs (t : ℤ) := terms.foldl (fun (cs : Array ℤ) e =>
  cs.set! e.2.1 (cs[e.2.1]!+e.2.2*t^e.1)) (Array.mkArray 8 0)

-- Integer determinant by summing the signed column assignments of the
-- first k rows. A nonzero modulus permits reduction at every stage.
def det (n : Nat) (mat : Array (Array ℤ)) (modulus : ℤ) : ℤ := Id.run do
  let red := fun (a : ℤ) => if modulus==0 then a else a%modulus
  let masks := 2^n
  let mut table := (Array.mkArray masks (0:ℤ)).set! 0 1
  for m in [0:masks-1] do
    let row := ((List.range n).filter (fun j => m.testBit j)).length
    let v := table[m]!
    let mut neg := false
    for j in (List.range n).reverse do
      if m.testBit j then neg := !neg
      else
        let h := m+2^j
        let a := v*(mat[row]!)[j]!
        table := table.set! h (red (table[h]!+(if neg then -a else a)))
  return table[masks-1]!

def disc (t : ℤ) : ℤ := Id.run do
  let cs : Array ℤ := (coeffs t).map (fun a => a%(961:ℤ))
  let der := ((List.range 7).map fun (i : Nat) => (Int.ofNat (i+1))*cs[i+1]!).toArray
  let mat := ((List.range 13).map fun i => ((List.range 13).map fun j =>
    if i<6 then (if i≤j && j≤i+7 then cs[7+i-j]! else 0)
    else (if i-6≤j && j≤i then der[i-j]! else 0)).toArray).toArray
  return det 13 mat 961

theorem simple_discriminant : disc 14=310 ∧ disc 45=403 ∧ Nat.Prime 31 := by native_decide

def encodedPhysical : Bool := Id.run do
  let n := 3
  let N := 8
  let t : ℤ := 2^66
  let Y := t^121
  let states := List.range 64
  let labs := (states.map (fun j => Physical97.label n N (j/N) (j%N))).toArray
  let reps := states.filter fun j => labs[j]! == j
  let wt := fun (a : Nat) => ((List.range n).filter (fun j => a.testBit j)).length
  let mat := (reps.map fun s => (reps.map fun h =>
    let a := s/N
    let b := s%N
    let z := ((states.filter (fun j => labs[j]! == h)).map fun j =>
      let c := j/N
      let d := j%N
      t^(15-wt (a ^^^ c)-wt ((Physical97.rot N a) ^^^ c)-
         wt (b ^^^ d)-wt ((Physical97.rot N b) ^^^ d)-wt (c ^^^ d))).sum
    (if h==s then Y else 0)-z).toArray).toArray
  let cs := coeffs t
  let P := cs.toList.reverse.foldl (fun s c => s*Y+c) 0
  return reps.length==8 && det 8 mat 0 == -Y*P

theorem physical_septic : encodedPhysical=true := by native_decide

-- Clear denominators at t=25/16, Y=X/16^15 and choose the monic sign.
def rationalTest := terms.foldl (fun (cs : Array Int) e =>
  let i := e.1
  let j := e.2.1
  cs.set! j ((cs[j]!-e.2.2*25^i*16^(15*(7-j)-i))%53)) (Array.mkArray 8 0)
theorem same_septic :
    (Root97.rows factorData).contains ([3,53]++rationalTest.toList.map Int.toNat)=true := by
  native_decide

theorem data_bounds :
    (terms.all (fun e => e.1≤15*(7-e.2.1) && e.2.1≤7))=true ∧
    (terms.map (fun e => e.2.2.natAbs)).sum<2^63 := by native_decide
end Radical97
