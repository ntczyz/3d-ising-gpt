import Lean
namespace GraphRead36
open Lean Elab Term
elab "physical36table%" : term => do
  let base := (System.FilePath.mk (← Lean.MonadLog.getFileName)).parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (base / "ProofTable36.dat"))
structure Row where
  level : Nat
  cut : Nat
  blockId : Nat
  codes : Array Nat
  deriving Inhabited
structure G where
  factor : Int
  offset : Int
  target : Nat
  rows : Array Row
  deriving Inhabited
def row (s : String) : Row :=
  match (s.splitOn " ").map String.toNat! with
  | l::k::b::es => ⟨l,k,b,es.toArray⟩
  | _ => panic! "invalid state"
def graph (s : String) : G :=
  match s.splitOn "\n" with
  | head::rs =>
    match head.splitOn " " with
    | [c,d,t] => ⟨c.toInt!,d.toInt!,t.toNat!,(rs.map row).toArray⟩
    | _ => panic! "invalid family"
  | _ => panic! "invalid graph"
def graphs : Array G := ((physical36table%.trim.splitOn "\n\n").map graph).toArray
def dest (e : Nat) := e/512/3
def grade (e : Nat) := e/512%3
def coeff (e : Nat) : Int := if e%2=0 then (e/2%256 : Nat) else -((e/2%256 : Nat) : Int)
end GraphRead36
