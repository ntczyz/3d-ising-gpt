import Root97
namespace Physical97

def rev (n a : Nat) := (List.range n).foldl (fun s i => 2*s+((a >>> i)%2)) 0
def rot (N a : Nat) := (2*a)%N + (2*a)/N
def named (N a b : Nat) := min (a*N+b) (b*N+a)
def label (n N a b : Nat) : Nat := Id.run do
  let mut x := a
  let mut y := b
  let mut best := a*N+b
  for _ in List.range n do
    for (i,j) in [(x,y),(rev n x,rev n y)] do
      best := min best (min (named N i j) (named N (N-1-i) (N-1-j)))
    x := rot N x
    y := rot N y
  return best

def check (n p : Nat) (cs : List Nat) : Bool := Id.run do
  let N := 2^n
  let labels := ((List.range (N*N)).map (fun i => label n N (i/N) (i%N))).toArray
  let reps := (List.range (N*N)).filter (fun i => labels[i]! == i)
  let mut pos := Array.mkArray (N*N) 0
  for (i,s) in reps.enum do pos := pos.set! s i
  let index := labels.map (fun i => pos[i]!)
  let count := ((List.range N).map (fun i =>
    ((List.range n).filter (fun j => i.testBit j)).length)).toArray
  let energy := ((List.range N).map (fun a => ((List.range N).map (fun c =>
    2*n-count[a ^^^ c]!-count[(rot N a) ^^^ c]!)).toArray)).toArray
  let eq := ((List.range (N*N)).map (fun j => n-count[(j/N) ^^^ (j%N)]!)).toArray
  let weights := ((List.range (5*n+1)).map (fun k => (25^k*16^(5*n-k))%p)).toArray
  let mut matrix := #[]
  for s in reps do
    let a := s/N
    let b := s%N
    let mut row := Array.mkArray reps.length 0
    for j in [0:N*N] do
      let i := index[j]!
      let k := (energy[a]!)[j/N]! + (energy[b]!)[j%N]! + eq[j]!
      row := row.set! i (row[i]!+weights[k]!)
    matrix := matrix.push (row.map (·%p))
  let mut v := Array.mkArray reps.length 1
  for c in (cs.take (cs.length-1)).reverse do
    let mut w := #[]
    for row in matrix do
      let mut x := c
      for j in [0:row.size] do x := x+row[j]!*v[j]!
      w := w.push (x%p)
    v := w
  return v.all (fun z : Nat => z==0)

theorem physical_free_vectors :
    ((Root97.rows factorData).all (fun row =>
      check row[0]! row[1]! (row.drop 2)))=true := by native_decide
end Physical97
