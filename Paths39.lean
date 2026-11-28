import Collective39
namespace Paths39
-- A vertex is (height, column, depth) encoded as h+2*x+2*w*z.
def near (w i : Nat) : List Nat :=
  [i ^^^ 1] ++ (if i/2%w+1<w then [i+2] else []) ++
  (if 0<i/2%w then [i-2] else []) ++ (if i/(2*w)<4 then [i+2*w] else []) ++
  (if 0<i/(2*w) then [i-2*w] else [])
def gap (a b : Nat) := (a-b)+(b-a)
def dist (w i j : Nat) := gap (i%2) (j%2) + gap (i/2%w) (j/2%w) +
  gap (i/(2*w)) (j/(2*w))
-- Return every simple path's occupied mask and length. Blocked vertices
-- are included in the returned mask; when passing the first path to
-- the second search, unblock its two protected terminals.
def paths (w target : Nat) : Nat → Nat → Nat → List (Nat × Nat)
  | 0, i, s => if i == target then [(s,0)] else []
  | r+1, i, s => if i == target then [(s,0)] else if r+1 < dist w i target then [] else
    ((near w i).filter (fun j => !s.testBit j)).bind fun j =>
      (paths w target r j (s ||| (1 <<< j))).map fun p => (p.1,p.2+1)
def counts (w col : Nat) : List Nat := Id.run do
  let a := 2*col
  let b := a+2
  let c := a+3
  let d := a+1
  let bd := (1 <<< b) ||| (1 <<< d)
  let first := paths w c 8 a (bd ||| (1 <<< a))
  return first.bind fun p =>
    (paths w d (12-p.2) b ((p.1 ^^^ bd) ||| (1 <<< b))).map fun q => p.2+q.2
def allLocal : Bool := (List.range 4).all fun left => (List.range 4).all fun right =>
  let xs := counts (left+2+right) left
  xs.all (· == 12) && xs.length == (if left==0 then 0 else 10)+(if right==0 then 0 else 10)
theorem local_crossings : allLocal = true := by native_decide
-- Each diagonal path costs at least four; a path that goes k columns
-- outside the terminal interval uses at least 2+2*k steps.
theorem sufficient_padding (p q k : Nat) (budget : p+q≤12) (other : 4≤q)
    (detour : 2+2*k≤p) : k≤3 := by omega
end Paths39

