import Count59
import Lean
namespace Cross92

-- Embed the microscopic integer input, exactly as supplied in the CSV.
elab "crossInput" : term => do
  let file := System.FilePath.mk (← Lean.MonadLog.getFileName)
  let dir := file.parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (dir / "Cross92.csv"))

def idx (k x y z : Nat) := ((k*18+x)*18+y)*18+z
def parsed : Array (Option Int) := Id.run do
  let mut a := Array.mkArray (18^4) (none : Option Int)
  for row in (crossInput : String).splitOn "\n" do
    match (row.trim.splitOn ",").map String.toInt? with
    | [some x,some y,some z,some n,some v] =>
      a := a.set! (idx n.toNat x.toNat y.toNat z.toNat) (some v)
    | _ => pure ()
  return a

def raw := parsed.map (fun v => v.getD 0)

abbrev Point := Int × Int × Int
def dist (p q : Point) :=
  (p.1-q.1).natAbs+(p.2.1-q.2.1).natAbs+(p.2.2-q.2.2).natAbs

def coverage (target : Point) (N : Nat) : Bool := Id.run do
  let a := parsed
  for x in [:N+1] do
    for y in [:x+1] do
      for z in [:y+1] do
        for k in [:N+1] do
          let d := x+y+z
          if d≤k && d%2==k%2 && k+dist (x,y,z) target≤N then
            if (a[idx k x y z]!).isNone then return false
  return true

def val (g : Array Int) (k : Nat) (p q : Point) : Int :=
  let i := (p.1-q.1).natAbs
  let j := (p.2.1-q.2.1).natAbs
  let l := (p.2.2-q.2.2).natAbs
  let lo := min i (min j l)
  let hi := max i (max j l)
  if i+j+l>k then 0 else g[idx k hi (i+j+l-hi-lo) lo]!

def direct (target : Point) (N : Nat) : List Int := Id.run do
  let g := raw
  let mut h : Array (List (Point × Int)) := #[]
  let mut result := #[]
  for n in [:N+1] do
    let mut row := []
    let mut top : Int := 0
    for i in [:2*n+1] do
      for j in [:2*n+1] do
        for l in [:2*n+1] do
          let p : Point := ((i:Int)-n,(j:Int)-n,(l:Int)-n)
          let radius := dist p (0,0,0)
          if radius≤n && radius%2==n%2 && dist p target+n≤N then
            let mut v : Int := if n=0 then 1 else 0
            for k in [:n] do
              for (q,c) in h[k]! do
                v := v-c*val g (n-k) p q
            if v != 0 then row := (p,v)::row
            if p==target then top := v
    h := h.push row
    result := result.push top
  return result.toList

theorem first_two :
    coverage (1,1,1) 11 ∧ coverage (2,1,1) 14 ∧
    (direct (1,1,1) 11).drop 9=[-8,0,-264] ∧
    (direct (2,1,1) 14).drop 12=[-24,0,-1552] := by native_decide
theorem third : coverage (2,2,1) 17 ∧
    direct (2,2,1) 17=List.replicate 15 0 ++ [-232,0,-20864] := by native_decide
end Cross92
