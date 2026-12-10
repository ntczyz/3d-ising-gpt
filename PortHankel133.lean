import Mathlib.Data.Nat.Bitwise

/-! Direct integer arithmetic mod 1009 on the four-site transverse square.
Index by the three low bits of an even four-bit mask; the fourth bit is
the parity of the other three. Square edges 01, 02, 13, 23 reduce to xor
masks 3, 5, 2, 4 respectively. t = 505 represents 1/2. -/
namespace PortHankel133

def bond (a : Array Nat) (flip : Nat) : Array Nat :=
  (List.range 8).toArray.map fun i => (a[i]! + 505 * a[Nat.xor i flip]!) % 1009

def advance (a : Array Nat) : Array Nat := Id.run do
  let b := [3,5,2,4].foldl bond a
  return (List.range 8).toArray.map fun i =>
    let sites := #[0,2,2,2,2,2,2,4]
    b[i]! * 505 ^ sites[i]! % 1009

def state : Nat → Array Nat
  | 0 => #[1,0,0,0,0,0,0,0]
  | n+1 => advance (state n)

def a (n : Nat) : Int := ((state n)[0]! : Nat)

theorem hankelMinor :
    (a 0 * (a 2 * a 4 - a 3 * a 3) -
     a 1 * (a 1 * a 4 - a 3 * a 2) +
     a 2 * (a 1 * a 3 - a 2 * a 2)) % 1009 = 319 := by decide

#print axioms hankelMinor
end PortHankel133
