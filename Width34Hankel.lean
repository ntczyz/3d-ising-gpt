import Width34
namespace Width34Hankel
open Width34 Pair32
-- Residue 505 is q=1/2 modulo 1009. Exact tensor factor for each of ten real longitudinal bonds.
def seq5 := Id.run do
  let p := 1009
  let d := tab 1024 (fun x => 505^(hor 5 x)%p)
  let mut v := tab 1024 (fun _ => 1)
  let mut s := #[]
  for _ in idx 283 do
    v := tab 1024 (fun x => d[x]!*v[x]!%p)
    s := s.push (v.foldl (·+·) 0%p)
    for j in idx 10 do
      v := tab 1024 (fun x => (v[x]!+505*v[x ^^^ (2^j)]!)%p)
  return s
def nonsingular := Id.run do
  let p := 1009
  let n := 142
  let s := seq5
  let mut h := ((idx n).map fun i => tab n (fun j => s[i+j]!)).toArray
  for k in idx n do
    let mut pivot := k
    for i in idx (n-k) do
      if h[k+i]![k]! != 0 then
        pivot := k+i
        break
    if h[pivot]![k]! == 0 then return false
    let v := h[pivot]!
    let swap := h[k]!
    h := (h.set! pivot swap).set! k v
    let inv := v[k]!^(p-2)%p
    if inv*v[k]!%p != 1 then return false
    for o in idx (n-k-1) do
      let i := k+1+o
      let mut row := h[i]!
      let c := row[k]!*inv%p
      for t in idx (n-k) do
        let j := k+t
        row := row.set! j ((row[j]!+neg p (c*v[j]!))%p)
      h := h.set! i row
  return true
theorem physical_rank142 : nonsingular=true := by native_decide
end Width34Hankel
