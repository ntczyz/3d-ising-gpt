import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
No global installation of a substituted proof. The project files are opened
as *data* from the locally compiled outputs. Only the mathematical dependency
closure is submitted to the empty Lean kernel. In particular there is no
preloaded Mathlib environment during the final check.
-/
open Lean
abbrev Table := Std.HashMap Name ConstantInfo

def pickup (get : Name → Option ConstantInfo) (roots : Array Name)
    (strict : Bool) : IO (Table × Array Name) := do
  let mut todo := roots
  let mut keep : Table := {}
  let mut absent : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if keep.contains n || absent.contains n then continue
    let some ci := get n | do
      if strict then throw <| IO.userError s!"missing dependency {n}"
      absent := absent.insert n
      continue
    unless ci.name == n do throw <| IO.userError s!"misnamed dependency {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"non-total constant {n}"
    if ci.isAxiom then
      if !([`propext,`Classical.choice,`Quot.sound].contains n) then
        throw <| IO.userError s!"unexpected axiom {n}"
      IO.println s!"standard axiom {n}"
    keep := keep.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      if !keep.contains dep then todo := todo.push dep
    if let .inductInfo x := ci then todo := todo ++ x.all.toArray
  return (keep, absent.toArray)

def lines (f : System.FilePath) : IO (Array String) := do
  let inputs := ((← IO.FS.readFile f).splitOn "\n").map (·.trimAscii.toString)
  return (inputs.filter (· != "")).toArray

def readRaw (paths : System.FilePath) : IO Table := do
  let mut data : Table := {}
  for p in ← lines paths do
    let (d, _) ← readModuleData p
    unless d.constants.size == d.constNames.size do throw <| IO.userError s!"bad object {p}"
    for ci in d.constants do
      if let some old := data[ci.name]? then
        unless old.type == ci.type && old.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do throw <| IO.userError s!"conflicting declarations {ci.name}"
      data := data.insert ci.name ci
  IO.println s!"Loaded {data.size} project declarations"
  return data

def writeBatch (path : System.FilePath) (items : Array Name) (data : Array ConstantInfo) : IO Unit := do
  let d : ModuleData := {
    isModule := false
    imports := #[]
    constNames := items
    constants := data
    extraConstNames := #[]
    entries := #[] }
  saveModuleData path `NervAudit.Dependencies d

def rootsOf (path : System.FilePath) : IO (Array Name) := do
  let roots := (← lines path).map String.toName
  unless roots.size > 0 do throw <| IO.userError "empty target list"
  return roots

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | ["imports", paths, out] =>
    let data ← readRaw paths
    let mut missing : Std.HashSet Name := {}
    for (_, ci) in data do
      for n in ci.getUsedConstantsAsSet do
        if !data.contains n then missing := missing.insert n
    IO.println s!"Project references {missing.size} external declarations"
    writeBatch out missing.toArray #[]
  | ["modules", request, out] =>
    let (requests, _) ← readModuleData request
    withImportModules #[{module := `Mathlib}] {} fun env => do
      let mut needs : Std.HashSet Name := {}
      let owners := env.header.moduleNames
      for n in requests.constNames do
        let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"unresolved name {n}"
        let owner := owners[idx.toNat]!
        if owner == `Mathlib then throw <| IO.userError "Mathlib root itself carries declarations"
        needs := needs.insert owner
      IO.println s!"External references resolved in {needs.size} real Mathlib and core modules"
      IO.FS.writeFile out (String.intercalate "\n" (needs.toList.map toString) ++ "\n")
  | ["collect", paths, targets, out] =>
    let raw ← readRaw paths
    let roots ← rootsOf targets
    for n in roots do
      if !raw.contains n then throw <| IO.userError s!"foreign root {n}"
    let (keep, missing) ← pickup (raw[·]?) roots false
    IO.println s!"Targets {roots.size}, reachable project declarations {keep.size}, external {missing.size}"
    writeBatch out missing #[]
  | ["shrink", request, out] =>
    let (requests, _) ← readModuleData request
    withImportModules #[{module := `Mathlib}] {} fun env => do
      let (keep, _) ← pickup env.toKernelEnv.find? requests.constNames true
      IO.println s!"Loaded {keep.size} Mathlib and core dependencies"
      (← IO.getStdout).flush
      let constants := keep.toArray.map Prod.snd
      writeBatch out (constants.map ConstantInfo.name) constants
  | ["check", paths, targets, external] =>
    let raw ← readRaw paths
    let roots ← rootsOf targets
    let (deps, _) ← readModuleData external
    let mut imported : Table := {}
    for ci in deps.constants do
      if raw.contains ci.name then throw <| IO.userError s!"duplicate external name {ci.name}"
      imported := imported.insert ci.name ci
    let find := fun n => raw[n]? <|> imported[n]?
    let (keep, _) ← pickup find roots true
    IO.println s!"Checking {roots.size} roots using {keep.size} reachable declarations from an empty kernel"
    (← IO.getStdout).flush
    let checked ← (← mkEmptyEnvironment).replay keep
    for n in roots do
      let some ci := checked.toKernelEnv.find? n | throw <| IO.userError s!"root omitted: {n}"
      let old := raw[n]!
      unless ci.type == old.type && ci.value? (allowOpaque := true) == old.value? (allowOpaque := true) do
        throw <| IO.userError s!"root changed: {n}"
    IO.println s!"All {roots.size} selected roots replayed and matched."
  | _ => throw <| IO.userError "expected imports, modules, collect, shrink or check"
