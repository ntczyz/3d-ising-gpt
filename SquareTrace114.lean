import Lean
namespace SquareTrace114

-- g is one of the eight square symmetries, encoded as transpose and two flips.
def imageSite (g i : Nat) : Nat :=
  let a := if g.testBit 0 then i%4 else i/4
  let b := if g.testBit 0 then i/4 else i%4
  (if g.testBit 1 then 3-a else a)*4 + (if g.testBit 2 then 3-b else b)

def images (g : Nat) : Array Nat := Id.run do
  let mut row := #[0]
  for i in [:16] do
    let bit := 2^(imageSite g i)
    row := row ++ row.map (· + bit)
  return row

def parity : Array Bool := Id.run do
  let mut row := #[false]
  for _ in [:16] do row := row ++ row.map (!·)
  return row

def checker := ((List.range 16).filter (fun i => (i/4+i%4)%2 == 0)).foldl
  (fun v i => v+2^i) 0

def traces (g : Nat) : Nat × Int := Id.run do
  let img := images g
  let signs := parity
  let mut dim := 0
  let mut tr : Int := 0
  for x in [:65536] do
    let y := img[x]!
    if x == y || x == 65535-y then dim := dim+1
    let z := x ^^^ checker
    if z == y || z == 65535-y then tr := tr + (if signs[x]! then -1 else 1)
  return (dim,tr)

def values := (List.range 8).map traces
theorem actual_traces : values =
    [(65536,0),(1024,0),(512,0),(32,32),(512,0),(32,32),(512,512),(1024,0)] := by native_decide
theorem totals : 65536+1024+512+32+512+32+512+1024 = 16*4324 ∧
    32+32+512 = 16*36 := by decide
#print axioms actual_traces
end SquareTrace114

