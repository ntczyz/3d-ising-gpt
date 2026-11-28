import Collective38

namespace Collective39
-- Eliminate an internal spin between arbitrary bond fugacities a,b.
theorem series_gate (a b x y : ℝ) :
    ((1+a*x)*(1+b*y)+(1-a*x)*(1-b*y))/2 = 1+(a*b)*x*y := by ring

-- For cyclically ordered terminals with arm products a,b,c,d,
-- the two complementary paths give each correlation numerator.
theorem cycle_pfaffian (a b c d : ℝ) :
    (1+a*b*c*d)*(a*c+b*d) =
    (a+b*c*d)*(c+a*b*d) - (a*b+c*d)*(b*c+a*d) +
    (d+a*b*c)*(b+a*c*d) := by ring

theorem cycle_uniform_cumulant (t : ℝ) :
   (1+t^4)*(2*t^2) - 2*(t+t^3)^2 - (2*t^2)^2 = -8*t^4 := by ring

-- Compute polynomial coefficients by evaluation in base 2^384, truncating
-- after degree 14. Physical weights before subtraction are nonnegative.
def bits := 384
def low := (1 <<< (bits*15))-1
def floorEdges : List Nat := (List.range 9).bind fun i =>
  (([1,3] : List Nat).filter (fun d => (d == 1 && i%3 < 2) || (d == 3 && i < 6))).map
    (fun d => 2^i+2^(i+d))
def width := 512
def vac : Array Nat := (Array.mkArray width 0).set! 0 1
def gate (v : Array Nat) (e : Nat) := (Array.range width).map fun i =>
  (v[i]! + (v[i ^^^ e]! <<< bits)) &&& low
def pop (i : Nat) := ((List.range 9).filter (fun j => i.testBit j)).length
def layer (v : Array Nat) :=
  let h := floorEdges.foldl gate v
  (Array.range width).map fun i => (h[i]! <<< (bits*pop i)) &&& low
def transfer : Nat → Array Nat
  | 0 => vac
  | n+1 => layer (transfer n)
-- signs encoded by comparing sums of positive terms modulo the truncation.
def check (v : Array Nat) (a b c d : Nat) (signAlt : Bool) (k coeff n : Nat)
    (positive : Bool) : Bool := Id.run do
  let w := v[0]! * v[a+b+c+d]!
  let p := v[a+b]! * v[c+d]!
  let q := v[a+c]! * v[b+d]!
  let r := v[a+d]! * v[b+c]!
  let m := (1 <<< (bits*(n+1)))-1
  let delta := coeff <<< (bits*k)
  return ((w + (if signAlt then q else 0) + (if positive then 0 else delta)) &&& m) ==
    ((p+r+(if signAlt then 0 else q)+(if positive then delta else 0)) &&& m)

-- 0,1,4,3 in cyclic order. Masks used below are powers of two.
def bundle : Bool := Id.run do
  let one := transfer 1
  let two := layer one
  let eight := transfer 8
  return check one 1 2 16 8 true 0 0 14 true &&
    check two 1 2 16 8 true 14 4 14 true &&
    check eight 1 2 16 8 true 14 4 14 true &&
    check eight 1 2 16 8 false 8 8 8 false &&
    check eight 2 8 32 128 false 8 2 8 false &&
    check eight 16 2 8 32 false 7 2 8 false
theorem physical_certificates : bundle = true := by native_decide

end Collective39

