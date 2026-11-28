import Root97

namespace Directional98
elab "directionData" : term => do
  let dir := (System.FilePath.mk (← Lean.MonadLog.getFileName)).parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (dir / "Directional98.csv"))

def rows := (((directionData : String).trim.splitOn "\n").drop 1).map fun s =>
  let r := s.trim.splitOn ","
  (r[0]!.toNat!,r[1]!.toNat!,r[2]!.toNat!,r[3]!.toNat!)
def orbitWeight (e : Nat × Nat × Nat × Nat) :=
  (if e.2.1 == e.2.2.1 then 1 else 2)*e.2.2.2
def sumUsing (f : Nat → Nat → Bool) :=
  ((rows.filter (fun e => f e.2.1 e.2.2.1)).map orbitWeight).sum

theorem exact_table_sums :
    sumUsing (fun _ _ => true) = 1393284 ∧ sumUsing (fun b _ => b==0) = 1372 ∧
    sumUsing (fun b c => (0<b) && b != c) % 16 = 0 ∧
    (rows.filter (fun e => e.2.1 == e.2.2.1 && orbitWeight e % 16 != 0)) =
      [(5,4,4,412568)] ∧ 412568%16=8 := by native_decide
end Directional98
