import Connected73

namespace Interface74

-- Row-major vertex numbers. An edge is stored as the mask of its two ends.
def edges : List Nat := [3,6,24,48,192,384,9,18,36,72,144,288]

-- High-temperature integer numerator, with t = 5/23.
def graphs : List (Nat × Nat × Nat) :=
  edges.foldl (fun rows edge =>
    rows.map (fun (s,k,w) => (s,k,23*w)) ++
    rows.map (fun (s,k,w) => (Nat.xor s edge,k+1,5*w))) [(0,0,1)]

def bits (s : Nat) := ((List.range 9).filter (fun i => s.testBit i)).length

def coefficients (leading : Bool) : Array Nat := Id.run do
  let mut c := Array.mkArray 512 0
  for (s,k,w) in graphs do
    if !leading || bits s == 2*k then
      c := c.set! s (c[s]! + (if leading then 1 else w))
  let mut a := Array.mkArray 5 0
  for s in List.range 512 do
    let j := bits s / 2
    a := a.set! j (a[j]! + c[s]!^2)
  return a

def coeffs : Array Nat := #[
  1911378715896670931525151015361, 1431108754196696562435624497700,
  361602878011245376213051338750, 34981294823848298168618812500,
  906426785158523057591015625]

theorem actual : (List.range 5).all (fun j =>
    (coefficients false)[j]! * coeffs[0]! == (coefficients false)[0]! * coeffs[j]!) = true := by
  native_decide

theorem leading : coefficients true = #[1,12,52,96,68] := by native_decide

def invariant {R : Type*} [CommRing R] (a b c d e : R) :=
  4*(12*a*e-3*b*d+c^2)^3 -
  (72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3)^2

theorem four_modes (p q r s : ℝ) :
    0 ≤ invariant 1 (p+q+r+s) (p*q+p*r+p*s+q*r+q*s+r*s)
      (p*q*r+p*q*s+p*r*s+q*r*s) (p*q*r*s) := by
  have h : invariant 1 (p+q+r+s) (p*q+p*r+p*s+q*r+q*s+r*s)
      (p*q*r+p*q*s+p*r*s+q*r*s) (p*q*r*s) =
      27*((p-q)*(p-r)*(p-s)*(q-r)*(q-s)*(r-s))^2 := by unfold invariant; ring
  rw [h]
  positivity

theorem negative : invariant (coeffs[0]! : ℤ) (coeffs[1]! : ℤ)
    (coeffs[2]! : ℤ) (coeffs[3]! : ℤ) (coeffs[4]! : ℤ) < 0 := by native_decide

theorem normalize (z a b c d e : ℝ) :
    invariant (z*a) (z*b) (z*c) (z*d) (z*e) = z^6*invariant a b c d e := by
  unfold invariant
  ring

theorem missing_ring (y : ℝ) : 1+12*y+52*y^2+96*y^3+68*y^4 =
    (1+6*y+8*y^2)^2+4*y^4 := by ring

end Interface74
