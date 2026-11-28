import Lean
import Jet36Data
namespace Jet37Data
open Lean Elab Term
elab "templates37%" : term => do
  let base := (System.FilePath.mk (← Lean.MonadLog.getFileName)).parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (base / "Jet37Families.dat"))
abbrev Spec := Jet36Data.Spec
def steps : List Int → List (Nat × Int)
 | h::d::r => (h.toNat,d)::steps r
 | _ => []
def parseSpec (t : String) : Spec :=
  let ns:=(t.trim.splitOn " ").map String.toInt!
  (ns.head!.toNat,steps ns.tail!)
def parseRecord (t : String) : Int × Int × Spec × Spec :=
  match t.splitOn "|" with
  | [cd,a,b] =>
    let vals:=(cd.splitOn " ").map String.toInt!
    (vals[0]!,vals[1]!,parseSpec a,parseSpec b)
  | _ => panic! "invalid term"
def terms := (templates37%.trim.splitOn "\n").map parseRecord
end Jet37Data

