import Sparse57
namespace Four58
open Sparse57
def isRet (p : Point) := code p % 7 == 0
def near (p : Point) := dirs.map (shift p)
def own (p : Point) : Point := ((near p).find? isRet).getD (0,0,0)
def hidden (p : Point) := (near p).filter (fun s => !(isRet s))
def block (p : Point) := ((p::hidden p).map own).eraseDups
def reps := (List.range 6).map (fun (i : Nat) => (((i:Int)+1,0,0) : Point))
-- At each possible central residue the owners of the central point and
-- its five hidden neighbors occupy exactly four coarse sites.
theorem three_other : reps.all (fun p => (block p).length==4) = true := by native_decide

-- Two neighboring trivalent branches with distinct owner labels can only
-- pass straight through the middle vertex if the eight necessary owners fit.
def straightCheck (p : Point) := dirs.all (fun a => dirs.all (fun b =>
  let u := shift p a
  let v := shift p b
  isRet u || isRet v || own u == own v ||
    ((block p ++ block u ++ block v).eraseDups.length < 8) || a == back b))
theorem no_turn : reps.all straightCheck = true := by native_decide

def axisRun (p d : Point) : Nat → List Point
  | 0 => []
  | n+1 => p :: axisRun (shift p d) d n
theorem no_seven : reps.all (fun p => dirs.all (fun d => (axisRun p d 7).any isRet)) = true := by
  native_decide

-- Catalogue every rooted four-spin label in range two of the origin.
def zero : Point := (0,0,0)
def centres := (([zero]++near zero++((near zero).bind near)).eraseDups).filter (fun p => !(isRet p))
def triples : List Point → List (List Point)
  | [] => []
  | a::xs => (xs.tails.bind (fun ys => match ys with
    | [] => []
    | b::bs => bs.map (fun c => [a,b,c]))) ++ triples xs
def sameSet (a b : List Point) := a.all b.contains && b.all a.contains
def labels := centres.bind (fun p => ((triples (hidden p)).map (fun a => (p::a).map own)).filter
    (fun a => a.eraseDups.length==4 && a.contains zero))
theorem four_labels : labels.length=96 ∧ labels.all (fun a => labels.countP (sameSet a)==4)=true := by
  native_decide
-- A symmetric +/-1 spin has fourth cumulant -2.
theorem fourth (m2 m4 : ℝ) (h2 : m2=1) (h4 : m4=1) : m4-3*m2^2 = -2 := by
  rw [h2,h4]; norm_num
end Four58

namespace Four58
open Sparse57
def pts : List Point := [(-3,0,1),(-2,-1,-1),(-2,1,0),(0,0,0),(-3,0,0),(-2,-1,0),(-2,0,-1),(-2,0,0),(-2,0,1),(-1,0,0)]
def edges := (List.range 10).bind fun i => ((List.range i).filter
    (fun j => (near pts[i]!).contains pts[j]!)).map (fun j => (i,j))
def base : Nat := 2^160
def term (r t : Nat) := ((List.range 64).map (fun h =>
  let s := t+16*h
  r^(edges.countP (fun e => s.testBit e.1 == s.testBit e.2)))).sum
def parity (r : Nat) (bit : Nat) := (((List.range 16).filter (fun t =>
    (List.range 4).countP t.testBit % 2 == bit)).map (term r)).prod
def positiveCert := Id.run do
  let P := parity (1+base) 0
  let M := parity (1+base) 1
  for i in List.range 89 do
    let a := (P/base^i)%base
    let b := (M/base^i)%base
    if i<7 || i>76 then
      if a != b then return false
    else
      if b≤a then return false
  return true
theorem actual_patch : edges.length=11 ∧ (pts.take 4).all isRet=true ∧
    (pts.drop 4).all (fun p => !(isRet p))=true ∧ positiveCert=true ∧
    parity 2 0*25339404500805136=parity 2 1*24182492050969681 := by native_decide
end Four58
