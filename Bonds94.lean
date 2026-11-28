import Fisher94

namespace Bonds94

-- Radial leaves in opposite pairs (0,1),(2,3),(4,5).
def choices : List (Nat × Nat) := (List.range 6).bind fun i =>
  ((List.range i).filter (fun j => i/2 != j/2)).map (fun j => (i,j))

def matchCount : List (Nat × Nat) → Nat → Nat
  | [], _ => 1
  | (i,j)::es,used =>
    matchCount es used + (if used.testBit i || used.testBit j then 0
      else matchCount es (used ||| (1 <<< i) ||| (1 <<< j)))

abbrev Vertex := ℤ × ℤ × ℤ
def steps : List Vertex := [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def walk : Nat → Vertex → List Vertex → Nat
  | 0, p, _ => if steps.contains (-p) then 1 else 0
  | k+1, p, used => (steps.map fun d =>
      if used.contains (p+d) then 0 else walk k (p+d) ((p+d)::used)).sum

theorem local_numbers : matchCount choices 0=51 ∧ walk 5 0 [0]=12*22 := by
  native_decide

end Bonds94
