import Mathlib.Algebra.BigOperators.Ring.List
namespace CubeFaces125
-- Four perimeter edges per layer, then four vertical edges.
def bd (e : Nat) : Nat := (e ^^^ ((2*e)%16 + e/8))%16
def closed (s : Nat) : Bool :=
  let bottom := s%16
  let top := (s/16)%16
  let vertical := s/256
  bd bottom == vertical && bd top == vertical
def encode (base faces : Nat) := (base ^^^ faces) + 16*faces + 256*bd faces
def words := ([0,15] : List Nat).bind fun base => (List.range 16).map (encode base)
theorem complete_cube :
  words.length = 32 ∧
  (List.range 4096).all (fun s => ((words.filter (· == s)).length ==
     (if closed s then 1 else 0))) = true := by native_decide
end CubeFaces125

