import Return34
namespace Return34Rank
-- All three modular computations start at the actual free vacuum; use every physical source.
def cut (kind : Nat) (s : Nat) : Bool :=
  match kind with
  | 0 => true
  | 1 => Return34.inQ s
  | _ => Return34.inQ s && Hidden31.sourceSize s == 2
def bond (v : Array Nat) (e : Nat) := Array.ofFn fun s : Fin 512 =>
  (v[s.val]!+51*v[s.val ^^^ e]!)%101
def powers := Array.ofFn fun k : Fin 10 => 51^k.val%101
def step (v : Array Nat) :=
  let h := Hidden31.edges.foldl bond v
  Array.ofFn fun s : Fin 512 => h[s.val]!*powers[Hidden31.sourceSize s.val]!%101
def restrictTo (kind : Nat) (v : Array Nat) :=
  Array.ofFn fun s : Fin 512 => if cut kind s.val then v[s.val]! else 0
def sequence (kind n : Nat) : Array Nat := Id.run do
  let seed := Array.ofFn fun s : Fin 512 => if s.val=0 then 1 else 0
  let mut v := restrictTo kind (step seed)
  let mut result := #[]
  for _ in List.range n do
    let h := step v
    result := result.push h[34]!
    v := restrictTo kind h
  return result
abbrev MatrixN := Array (Array Nat)
def indexRows (n : Nat) (f : Nat → Nat → Nat) := Array.ofFn fun i : Fin n =>
  Array.ofFn fun j : Fin n => f i.val j.val
-- Gaussian elimination constructs a proposed inverse; final acceptance is an
-- independent 101-residue product check, not the elimination exit status.
def inverse (n : Nat) (h : MatrixN) : MatrixN := Id.run do
  let mut a := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin (2*n) =>
    if j.val<n then (h[i.val]!)[j.val]! else if j.val=n+i.val then 1 else 0
  for i in List.range n do
    let mut pivot := i
    for j in List.range n do
      if i≤j && (a[j]!)[i]! != 0 then pivot := j
    let ri := a[i]!
    let rp := a[pivot]!
    a := (a.set! pivot ri).set! i rp
    let scale := rp[i]!^99%101
    let row := rp.map (fun x => x*scale%101)
    a := a.set! i row
    for j in List.range n do
      if i != j then
        let old := a[j]!
        let k := old[i]!
        a := a.set! j (Array.ofFn fun l : Fin (2*n) =>
          (old[l.val]!+101-(k*row[l.val]!)%101)%101)
  return indexRows n fun i j => (a[i]!)[n+j]!
def certificate (kind n : Nat) : Bool := Id.run do
  let vals := sequence kind (2*n-1)
  let h := indexRows n (fun i j => vals[i+j]!)
  let b := inverse n h
  for i in List.range n do
    for j in List.range n do
      let z := (List.range n).foldl (fun a k => a+(h[i]!)[k]!*(b[k]!)[j]!) 0
      if z%101 != (if i=j then 1 else 0) then return false
  return true
set_option maxRecDepth 8000 in
theorem free_full_rank : certificate 0 48=true := by native_decide
set_option maxRecDepth 8000 in
theorem free_memory_rank : certificate 1 42=true := by native_decide
set_option maxRecDepth 8000 in
theorem pair_memory_rank : certificate 2 5=true := by native_decide
end Return34Rank

