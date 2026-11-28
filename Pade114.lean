import Lean
namespace Pade114

def parse (s : String) : Array (Array Nat) :=
  ((s.trim.splitOn "\n").map (fun line =>
    ((line.trim.splitOn " ").map (fun t => t.toNat!)).toArray)).toArray

def pack (v : Array Nat) := v.foldr (fun x n => (n <<< 48)+x) 0
def mask : Nat := 2^48-1
def sameMod (p n x y : Nat) : Bool := Id.run do
  let mut a := x
  let mut b := y
  for _ in [:n] do
    if (a &&& mask)%p != (b &&& mask)%p then return false
    a := a >>> 48
    b := b >>> 48
  return true

def check (s : String) (p size deg : Nat) : Bool := Id.run do
  let rows := parse s
  if rows.size != 5 then return false
  for v in rows do
    if !(v.all (· < p)) then return false
  let seq := rows[0]!
  let q := rows[1]!
  let num := rows[2]!
  let u := rows[3]!
  let v := rows[4]!
  if seq.size != 2*size || q.size != deg+1 || q[deg]! == 0 || q[0]! == 0 then return false
  if num.size > deg || u.size > deg || v.size > deg then return false
  if 2*(deg+1)*p^2 >= 2^48 then return false
  return sameMod p seq.size (pack seq * pack q) (pack num) &&
    sameMod p (2*deg+2) (pack u * pack num + pack v * pack q) 1

def strip := include_str "Pade35_114.txt"
def square := include_str "Pade44_114.txt"
theorem strip_pade : check strip 65521 4320 4320 = true := by native_decide
theorem square_pade : check square 65519 4324 4285 = true := by native_decide
#print axioms strip_pade
#print axioms square_pade
-- Compute free physical moments from the open rectangle, with no orbit reduction.
def initial (h w prime steps : Nat) : Array Nat := Id.run do
  let a := h*w
  let n := 2^a
  let q := (prime+1)/2
  let mut weights := #[]
  for x in [:n] do
    let mut e := 0
    for i in [:h] do
      for j in [:w] do
        let k := i*w+j
        if i+1<h && x.testBit k != x.testBit (k+w) then e := e+1
        if j+1<w && x.testBit k != x.testBit (k+1) then e := e+1
    weights := weights.push (q^e % prime)
  let mut v := Array.mkArray n 1
  let mut sums := #[]
  for _ in [:steps] do
    let mut total := 0
    for x in [:n] do
      let z := weights[x]! * v[x]! % prime
      v := v.set! x z
      total := total+z
    sums := sums.push (total%prime)
    for j in [:a] do
      let bit := 2^j
      for x in [:n] do
        if !(x.testBit j) then
          let y := x+bit
          let l := v[x]!
          let r := v[y]!
          v := (v.set! x ((l+q*r)%prime)).set! y ((r+q*l)%prime)
  return sums

theorem physical_prefixes :
    initial 3 5 65521 4 = ((parse strip)[0]!).extract 0 4 ∧
    initial 4 4 65519 4 = ((parse square)[0]!).extract 0 4 := by native_decide
end Pade114

