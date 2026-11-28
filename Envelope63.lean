import Renew63

namespace Envelope63
def pc (s n : Nat) := ((List.range n).filter (fun k => s.testBit k)).length
def weight (s : Nat) : Nat := Id.run do
  let i := pc s 4
  let j := pc (s >>> 4) 4
  let a := min i j
  let b := max i j
  let pair := if a+b ≤ 4 then (a,b) else (4-b,4-a)
  return match pair with
  | (0,0) => 1000000000000000
  | (0,1) => 825544500096820
  | (0,2) => 707409334523814
  | (0,3) => 634495398042059
  | (0,4) => 599935832654030
  | (1,1) => 717215288648816
  | (1,2) => 652621263838460
  | (1,3) => 625874692954072
  | _ => 634883000309527
def cost (s t : Nat) :=
  let i := pc t 4
  let j := pc (t >>> 4) 4
  pc (s ^^^ t) 8 + i*(4-j) + j*(4-i)
def cert := (List.range 256).all (fun s =>
  let out := ((List.range 256).map (fun t =>
    let k := cost s t
    9^k * 14^(24-k) * weight t)).sum
  let v := 14^24 * weight s
  28249830163*v < 10^10*out && 10^10*out < 28249830165*v)
theorem all_rows : cert = true := by native_decide

-- Opposite corners count every unoriented four-cycle exactly twice.
def twiceSquares (n : Nat) (edge : Nat → Nat → Bool) :=
  ((List.range n).map (fun a => ((List.range n).map (fun b =>
    if a < b then Nat.choose ((List.range n).filter
      (fun j => edge a j && edge b j)).length 2 else 0)).sum)).sum
def adj6 (i j : Nat) := (i+1)%6 == j || (j+1)%6 == i
theorem transverse_counts :
    twiceSquares 8 (fun i j => decide (i < 4) != decide (j < 4)) = 72 ∧
    twiceSquares 36 (fun i j =>
      (i/6 == j/6 && adj6 (i%6) (j%6)) ||
      (i%6 == j%6 && adj6 (i/6) (j/6))) = 72 := by native_decide
end Envelope63
