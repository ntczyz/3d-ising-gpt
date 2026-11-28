import Weight93
namespace Lift94

-- In S_m write a+bz in the T_m basis (x^i y^j). Two consecutive
-- m^2-bit words encode a,b, with no quotient test borrowed from Python.
def shift (m dx dy w : Nat) :=
  (List.range (m*m)).foldl (fun acc k =>
    if w.testBit k then
      acc ^^^ (1 <<< ((((k/m+dx)%m)*m)+(k%m+dy)%m))
    else acc) 0

def nz (m : Nat) (s : Nat × Nat) : Nat × Nat :=
  let (a,b) := s
  (b,a ^^^ shift m 1 0 b ^^^ shift m (m-1) 0 b ^^^
       shift m 0 1 b ^^^ shift m 0 (m-1) b)

def code (m i : Nat) (scaled : Bool) :=
  let z := i%m
  let pair := (List.range z).foldl (fun v _ => nz m v) (1 <<< (i/m),0)
  let w := pair.1 + (pair.2 <<< (m*m))
  if scaled && w.testBit (2*m*m-1) then w ^^^ ((1 <<< (2*m*m))-1) else w

-- At L=4 a vanishing six-term sum is single-color, by Weight93.
-- Normalize one site to 0. Enumerate all choices of five other even sites.
def base4 : Nat := Id.run do
  let v := ((List.range 63).map (·+1)).filter (fun i => (i/16+i/4%4+i%4)%2==0)
  let t := (v.map (fun i => code 4 i false)).toArray
  let mut out := 0
  for i in [:t.size] do
    for j in [:i] do
      for k in [:j] do
        for l in [:k] do
          for r in [:l] do
            if t[i]! ^^^ t[j]! ^^^ t[k]! ^^^ t[l]! ^^^ t[r]! == 1 then out := out+1
  return out

-- A half-period lift of all three coordinates.
def choices (m x y z : Nat) (scaled : Bool) :=
  (List.range 8).map fun i =>
    let h := m/2
    code m (((x+h*(i/4))*m+(y+h*(i/2%2)))*m+(z+h*(i%2))) scaled

def pairs (t : List Nat) := (List.range t.length).bind (fun i =>
  (List.range i).map (fun j => t.get! i ^^^ t.get! j))

-- Zero projection, after translation the three parity residues in the
-- scaled 4-grid are e_x,e_y,e_z, each occupied by two distinct lifts.
def zero4 (scaled : Bool) := Id.run do
  let a := pairs (choices 4 1 0 0 scaled)
  let b := pairs (choices 4 0 1 0 scaled)
  let c := pairs (choices 4 0 0 1 scaled)
  let mut n := 0
  for i in a do
    for j in b do
      for k in c do
        if i ^^^ j ^^^ k == 0 then n := n+1
  return n

def triple (a b c : List Nat) := a.bind (fun i => b.bind (fun j => c.map (fun k => i ^^^ j ^^^ k)))

-- Nonzero projection of maximum radius: lifts over the six distinct
-- residues +e_x,-e_x,+e_y,-e_y,+e_z,-e_z modulo four.
def ext8 (scaled : Bool) := Id.run do
  let a := triple (choices 8 1 0 0 scaled) (choices 8 3 0 0 scaled) (choices 8 0 1 0 scaled)
  let b := triple (choices 8 0 3 0 scaled) (choices 8 0 0 1 scaled) (choices 8 0 0 3 scaled)
  let mut n := 0
  for i in a do
    for j in b do
      if i==j then n := n+1
  return n

theorem fixed_grids :
    base4=6 ∧ zero4 false=8 ∧ zero4 true=8 ∧ ext8 false=8 ∧ ext8 true=8 := by native_decide
end Lift94
