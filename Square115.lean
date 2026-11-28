import SquareWitness115
import SquareTrace114
namespace Square115
open SquareTrace114

def size := 65536
def reps : Array Nat := Id.run do
  let mut a := (Array.range size)
  for g in [:8] do
    let p := images g
    for i in [:size] do
      let y := p[i]!
      a := a.set! i (min a[i]! (min y (65535-y)))
  return a

def pop : Array Nat := Id.run do
  let mut a := #[0]
  for _ in [:16] do a := a ++ a.map (· + 1)
  return a

def extend (w : Array (Nat × Int)) := Id.run do
  let mut a := Array.mkArray size (0:Int)
  for (r,t) in w do a := a.set! r t
  return reps.map (fun r => a[r]!)

def jact (a : Array Int) := (Array.range size).map fun i =>
  (if parity[i]! then -1 else 1)*a[i ^^^ checker]!

def walsh (a : Array Int) := Id.run do
  let mut v := a
  for j in [:16] do
    let bit := 2^j
    for x in [:size] do
      if !(x.testBit j) then
        let y := x+bit
        let l := v[x]!
        let r := v[y]!
        v := (v.set! x (l+r)).set! y (l-r)
  return v

def energy (i : Nat) :=
  pop[((i ^^^ (i >>> 1)) &&& 0x7777)]! + pop[((i ^^^ (i >>> 4)) &&& 0xfff)]!

def check (v : Array Int) (k : Nat) := Id.run do
  let f := walsh v
  return v.any (· != 0) && ((Array.range size).all fun i =>
    (v[i]! == 0 || energy i == 12) && (f[i]! == 0 || pop[i]! == k)) &&
    v.foldl (·+·) 0 == 0

def test :=
  let a := extend SquareWitness115.plus
  let b := extend SquareWitness115.center
  check a 6 && check (jact a) 10 && check b 8 && jact b == b.map (-·)

theorem actual_support : test = true := by native_decide

theorem dimension_bound (centerPlus centerMinus distinct : Nat)
    (trace36 : centerPlus = centerMinus+36) (oddMode : 1 ≤ centerMinus)
    (spectral : distinct + centerPlus + centerMinus + 2 ≤ 4324+1) :
    distinct ≤ 4285 := by omega
end Square115
