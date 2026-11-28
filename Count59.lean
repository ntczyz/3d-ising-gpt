import Four58
namespace Count59
open Sparse57
open Four58 (near isRet own)
def terminals : List Point := [(-3,0,1),(-1,-1,1),(-1,0,-2),(-1,1,2),(0,-1,-4),
  (0,0,0),(0,1,-3),(0,2,1),(1,-2,1),(1,-1,-2),(1,0,-5),(1,0,2),
  (1,1,-1),(1,2,-4),(2,0,-3),(3,0,-1)]
def pts := (terminals.bind near).toArray
def indices := List.range 96
def ids := List.range 16
def nb := (indices.map (fun i => indices.filter (fun j => (near (pts.get! i)).contains (pts.get! j)))).toArray
def candidates (i : Nat) := (List.range 6).map (fun j => 6*i+j)
def viable (ds : Array Nat) (fixed v : Nat) (nbs : Array (List Nat)) := Id.run do
  let dom := ds.set! fixed (2^(v%6))
  let links := (ids.map (fun i => (candidates i).foldl (fun acc x =>
    if !(dom.get! i).testBit (x%6) then acc else (nbs.get! x).foldl (fun w y =>
      if (dom.get! (y/6)).testBit (y%6) then w ||| 2^(y/6) else w) acc) 0)).toArray
  let mut seen := 1
  for _ in ids do
    let s := ids.foldl (fun a i => if seen.testBit i then a ||| links.get! i else a) seen
    if s==seen then break
    seen := s
  return seen==65535
def prune (ds : Array Nat) (nbs : Array (List Nat)) :=
  (ids.map (fun i => ((candidates i).filter (fun v =>
    (ds.get! i).testBit (v%6) && viable ds i v nbs)).foldl (fun a v => a+2^(v%6)) 0)).toArray
theorem no_connected_lift : ((List.range 3).foldl (fun ds _ => prune ds nb) (Array.mkArray 16 63)).contains 0 = true := by native_decide

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a::xs => xs.map (fun b => (a,b)) ++ pairs xs

def allZ := ((pts.toList.bind near).eraseDups.filter (fun z => !(isRet z)))
-- Store one mask per embedding; duplicate masks preserve multiplicities.
def treeCount (z : Point) (nbs : Array (List Nat)) (ps : Array Point) := Id.run do
  let roots := indices.filter (fun i => (near z).contains (ps.get! i))
  if roots.length < 2 then return 0
  let edges := (indices.map (fun i => pairs ((nbs.get! i).filter (fun j => ps.get! j != z)))).toArray
  let seed := (indices.map (fun i => [2^(i/6)])).toArray
  let mut tbl := seed
  for _ in List.range 7 do
    tbl := (indices.map (fun i =>
      let b := 2^(i/6)
      b :: ((edges.get! i).bind (fun (a,c) =>
        (tbl.get! a).bind (fun u => if u &&& b != 0 then [] else
            ((tbl.get! c).filter (fun v => (u ||| b) &&& v == 0)).map (fun v => u ||| b ||| v)))))).toArray
  return ((pairs roots).map (fun (a,b) => ((tbl.get! a).map (fun u =>
    (tbl.get! b).count (65535 ^^^ u))).sum)).sum

theorem labels : terminals.all isRet=true ∧ pts.size=96 ∧ pts.toList.eraseDups.length=96 := by native_decide
theorem complete_count :
    (allZ.map (fun z => (z,treeCount z nb pts))).filter (fun e => e.2 != 0) = [((1,0,0),8)] := by
  native_decide
end Count59

