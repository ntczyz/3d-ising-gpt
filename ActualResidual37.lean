import PositiveResidual37
import PlanarTrial37
namespace ActualResidual37
open PlanarTrial37
def tab {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn (fun i : Fin n => f i.val)
def audit : Bool := Id.run do
  let a:=47; let b:=968
  let u:=tab 4096 fun s =>
    let d:=(matching.filter (diff s)).length
    (b+a)^(6-d)*(b-a)^d
  let edge:=tab 4096 fun s => 2^(17-(edges.filter (diff s)).length)
  let Z:=((List.range 4096).map fun i => edge[i]! * u[i]!^2).sum
  let mut f:=tab 4096 fun i => ((edge[i]! * u[i]! : Nat):Int)
  for k in List.range 12 do
    let old:=f
    f:=tab 4096 fun s => if s.testBit k then old[s ^^^ (2^k)]! - old[s]!
                        else old[s]! + old[s ^^^ (2^k)]!
  let n2:=((List.range 4096).map fun i =>
    let count:=((List.range 12).filter i.testBit).length
    (3:Int)^(12-count)*(f[i]!)^2).sum
  let den : Int:=2^41*(Z:Int)
  let rd : Int:=denominator a b
  let rn : Int:=numerator a b
  let gap : Int:=11*3^8*(f[0]!)^2
  let subset:=(edges.filter fun p => !(matching.contains p)).map fun (s,t) =>
      (3:Int)^10*(f[2^s+2^t]!)^2
  let interval := fun (v d l : Int) => l*d ≤ (10^8:Int)*v ∧ (10^8:Int)*v ≤ (l+1)*d
  return decide (interval (rn*den+rd*gap) (rd*den) 132677984 ∧
    interval (rn*den+rd*subset.sum) (rd*den) 138891738 ∧ interval n2 den 166043978)
theorem checked : audit=true := by native_decide
end ActualResidual37


