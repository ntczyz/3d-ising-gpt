import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
namespace Tensor26

-- Bits from the two horizontal elementary faces to the three crossed row bonds.
def boundary (p : Nat) : Nat := p ^^^ (p <<< 1)
def character (s m : Nat) : Int :=
  if ((List.range 3).filter (fun i => s.testBit i && m.testBit i)).length % 2 == 0
  then 1 else -1
def sumChar (a b c : Nat) : Int := ((List.range 8).map
  (fun s => character s a * character s b * character s c)).sum
-- Exact power-series coefficient of the incoming Walsh transform:
-- h indexes the two occupied transverse bonds, l the three longitudinal bonds.
def coefficient (p q h l : Nat) :=
  sumChar (boundary p) (boundary h) l *
  sumChar (boundary q) l 0
theorem kernel_coefficients : (List.range 4).all (fun p =>
    (List.range 4).all (fun q => (List.range 4).all (fun h =>
    (List.range 8).all (fun l => coefficient p q h l ==
      (if h == (p ^^^ q) && l == boundary q then 64 else 0))))) := by native_decide

-- Orthogonality also gives the inverse transform on even fields.
theorem orthogonal : (List.range 4).all (fun p => (List.range 4).all
    (fun q => sumChar (boundary p) (boundary q) 0 == (if p==q then 8 else 0))) := by
  native_decide

-- Binary frontier 00,11,11,00 recovers the length-eight boundary while the
-- four central spokes vanish.
def weightCount (p : Nat) := ((List.range 3).filter p.testBit).length
theorem ringFront : [weightCount (0 ^^^ 3),weightCount (boundary 3),
    weightCount (3 ^^^ 3),weightCount (boundary 3),weightCount (3 ^^^ 0)]
    = [2,2,0,2,2] := by native_decide
theorem spur (a b : ℝ) : a^8 - a^8*b^8 = a^8*(1-b^8) := by ring
end Tensor26
