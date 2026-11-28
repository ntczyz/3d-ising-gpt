import Cap80
namespace DeepCap80

abbrev Pt := Nat × Nat × Nat
def level (h : Nat) : List Pt := (List.range (h+1)).bind (fun i =>
  (List.range (h-i+1)).map (fun j => (i,j,h-i-j)))
def delta (a b : Nat) := (a-b)+(b-a)
def near (p q : Pt) :=
  delta p.1 q.1 + delta p.2.1 q.2.1 + delta p.2.2 q.2.2 == 1
def mask (pts : List Pt) (p : Pt) :=
  (pts.enum.map (fun (i,v) => if near p v then 2^i else 0)).sum
def count (s : Nat) := ((List.range 16).filter (fun j => s.testBit j)).length

def ratio (a b : Nat) : ℚ := Id.run do
  let mid := level 2 ++ level 3
  let bottom := (level 1).map (mask mid)
  let top := (level 4).map (mask mid)
  let parents := ((level 3).map (mask (level 2))).toArray
  let pop := (Array.range 65536).map count
  let wt := (Array.range 4).map (fun d => (Array.range (d+1)).map (fun k =>
    let v := a^k*b^(d-k)
    let w := b^k*a^(d-k)
    ((v+w : Nat),(v : Int)-w)))
  let powers := (Array.range 19).map (fun j => a^j*b^(18-j))
  let mut Z := 0
  let mut C : Int := 0
  for s in [:65536] do
    let mut cuts := 0
    for j in [:10] do
      let m := parents[j]!
      let k := pop[Nat.land m s]!
      cuts := cuts + (if s.testBit (6+j) then pop[m]!-k else k)
    let mut high := powers[cuts]!
    for m in top do
      high := high*((wt[pop[m]!]!)[pop[Nat.land m s]!]!).1
    let mut z := high
    let mut c : Int := high
    for (i,m) in bottom.enum do
      let (v,w) := (wt[pop[m]!]!)[pop[Nat.land m s]!]!
      z := z*v
      c := c*(if i<2 then w else (v : Int))
    Z := Z+z
    C := C+c
  return (C : ℚ)/Z

theorem deep_benchmark : Cap80.contracts (21107/100000) (ratio 78893 121107) := by
  native_decide
end DeepCap80
