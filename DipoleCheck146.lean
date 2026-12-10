import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace DipoleCheck146

/-- Bounding square has a 26-step margin. No walk of at most 24 steps from
    (1,0) can leave it. The origin is deleted before each new step. -/
def moments : Array Nat := Id.run do
  let w := 55
  let zero := 27*w+27
  let source := zero+1
  let mut row := (Array.mkArray (w*w) 0).set! source 1
  let mut m := #[1]
  for _ in [:24] do
    let mut next := Array.mkArray (w*w) 0
    for i in [1:w-1] do
      for j in [1:w-1] do
        let p := i*w+j
        if p != zero then
          next := next.set! p (2*(row[p-1]!+row[p+1]!+row[p-w]!+row[p+w]!))
    row := next
    m := m.push row[source]!
  return m

def free (n : Nat) : Int := if n%2=0 then (2:Nat)^n*(n.choose (n/2))^2 else 0

def test : Bool := Id.run do
  let m := moments
  let mut inv : Array Int := #[1]
  for n in [1:27] do
    let s := ((List.range n).map (fun j => free (n-j)*inv[j]!)).sum
    inv := inv.push (-s)
  return (List.range 25).all (fun j =>
    (64:Int)*(free j-(m[j]!:Int)) == free (j+2)+inv[j+2]!)

theorem integer_moments : test=true := by native_decide

/-- Horizontal and vertical symmetry makes each nearest-neighbor free Green
    entry B identical, so the origin equation is λG−8B=1. -/
theorem rank_one (g b l : Rat) (nz : g≠0) (eqn : l*g-8*b=1) :
    g-b*b/g = (1-l^2/64)*g+l/32-1/(64*g) := by
  have hb : b=(l*g-1)/8 := by linarith
  rw [hb]
  field_simp
  ring

#print axioms integer_moments
#print axioms rank_one
end DipoleCheck146
