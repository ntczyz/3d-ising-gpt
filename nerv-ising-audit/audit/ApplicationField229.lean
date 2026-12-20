import Lean.CoreM

/-!
Pack only the applications stated in CriticalField229.lean for independent replay.
The output of this utility is untrusted data, never an import into a proof.
SplitClosure reads these expressions, locates the actual two operands, and
checks every proof from an empty kernel environment. No constant receives a
replacement value, no axiom and no tactic or theorem environment is supplied.
-/
open Lean

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw <| IO.userError "expected statements and output"
  let mut items : Array ConstantInfo := #[]
  let rows := (← IO.FS.readFile input).splitOn "\n"
  for row in rows do
    let line := row.trimAscii.toString
    if !line.isEmpty then
      let root :: law :: proof :: args := line.splitOn " " | throw <| IO.userError s!"unexpected application {line}"
      let key (s : String) : Name := Name.str (Name.mkSimple "Rev229") s
      if args.isEmpty || args.length > 2 then throw <| IO.userError "expected one or two arguments"
      let term := args.foldl (fun e x => mkApp e (mkConst (key x))) (mkConst (key proof))
      let tail := String.intercalate " " (args.map (fun x => "Rev229." ++ x))
      let ci : ConstantInfo := .thmInfo {
        name := key root
        levelParams := []
        type := mkConst (key law)
        value := term }
      items := items.push ci
      IO.println s!"{ci.name} : Rev229.{law} := Rev229.{proof} {tail}"
  if items.isEmpty then throw <| IO.userError "no application"
  let d : ModuleData := {
    isModule := false
    imports := #[]
    constNames := items.map ConstantInfo.name
    constants := items
    extraConstNames := #[]
    entries := #[] }
  saveModuleData output `Rev229.FieldApplications d
