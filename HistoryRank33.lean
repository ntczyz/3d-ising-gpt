import Chains33
namespace HistoryRank33
abbrev Mat := Array (Array Nat)
def neighbors : Array (List Nat) := #[[0,1,2,3],[3,0],[0,1],[1,2],[2,3]]
def dist (a i b : Nat) := (neighbors[i]!.filter (fun j => a.testBit j != (b==1))).length
def cell (hist : List Nat) (i b : Nat) :=
  match hist with
  | [] => 1
  | a::as =>
    let init := (51^dist a i 0 % 101,51^dist a i 1 % 101)
    let pair := as.foldl (fun (xy : Nat × Nat) c =>
      ((xy.1+51*xy.2)*51^dist c i 0%101,(51*xy.1+xy.2)*51^dist c i 1%101)) init
    if b=0 then pair.1 else pair.2
def entry (hist : List Nat) (s : Nat) := (List.range 5).foldl (fun a i =>
  a*cell hist i (if s.testBit i then 1 else 0)%101) 1
def words2 : List (List Nat) := [[0, 0], [0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [0, 6], [0, 7], [0, 8], [0, 9], [0, 11], [0, 12], [0, 13], [0, 14], [0, 15], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [1, 8], [1, 9], [1, 11], [1, 12], [1, 13], [2, 0], [2, 1]]
def words3 : List (List Nat) := [[0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 0, 4], [0, 0, 5], [0, 0, 6], [0, 0, 7], [0, 0, 8], [0, 0, 9], [0, 0, 11], [0, 0, 12], [0, 0, 13], [0, 0, 14], [0, 0, 15], [0, 1, 0], [0, 1, 1], [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 1, 5], [0, 1, 6], [0, 1, 7], [0, 1, 8], [0, 1, 9], [0, 1, 11], [0, 1, 12], [0, 1, 13], [0, 2, 0], [0, 2, 1], [0, 3, 0], [0, 3, 1]]
def make (words : List (List Nat)) (cols : List Nat) : Mat :=
  (words.map fun w => (cols.map fun c => entry w c).toArray).toArray
def idAt (i j : Nat) : Nat := if i=j then 1 else 0
-- Gaussian elimination only proposes the inverse. All entries of both matrices
-- are checked by a separate final multiplication.
def inverse (m : Mat) : Mat := Id.run do
  let n := m.size
  let mut a := ((List.range n).map (fun i => m[i]! ++
    ((List.range n).map (idAt i)).toArray)).toArray
  for j in List.range n do
    let some k := (List.range n).find? (fun i => i≥j && (a[i]!)[j]! != 0) | return #[]
    let u := a[j]!
    a := a.set! j (a[k]!)
    a := a.set! k u
    let z := (a[j]!)[j]! ^ 99 % 101
    let row := a[j]!.map (fun v => v*z%101)
    a := a.set! j row
    for i in List.range n do
      if i != j then
        let r := a[i]!
        let c := r[j]!
        a := a.set! i (((List.range (2*n)).map (fun s =>
          (r[s]!+(101-c)*row[s]!)%101)).toArray)
  return a.map (fun r => r.extract n (2*n))
def cert (m : Mat) (n : Nat) : Bool := Id.run do
  let b := inverse m
  if b.size != n || m.size != n then return false
  for i in List.range n do
    for j in List.range n do
      if ((List.range n).foldl (fun s k => s+(m[i]!)[k]!*(b[k]!)[j]!) 0)%101 != idAt i j then return false
  return true
theorem rank30_witness :
    cert (make words2 ((List.range 32).filter (fun i => i != 20 && i != 21))) 30=true := by native_decide
theorem rank32_witness : cert (make words3 (List.range 32)) 32=true := by native_decide
def words1 : List (List Nat) := [[0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [11], [12], [13], [14], [15]]
theorem rank15_witness : cert (make words1 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 19]) 15=true := by native_decide
end HistoryRank33

