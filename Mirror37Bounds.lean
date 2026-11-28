import Mirror37
import Lean
namespace Mirror37Bounds
open Lean Elab Term
elab "mirror37witness " file:str : term => do
  let base := (System.FilePath.mk (← Lean.MonadLog.getFileName)).parent.getD "."
  return Lean.mkStrLit (← IO.FS.readFile (base/file.getString))
def files := [mirror37witness "Mirror37Witness3x4_0.dat",mirror37witness "Mirror37Witness3x4_2.dat",
  mirror37witness "Mirror37Witness3x4_4.dat",mirror37witness "Mirror37Witness3x4_6.dat"]
def tab (f : Nat → Nat) : Array Nat := Array.ofFn (fun i : Fin 4096 => f i.val)
def bits (a : Nat) := ((List.range 6).filter (fun i => a.testBit i)).length
def keep (k s z : Nat) := bits s ≤ k && bits s % 2==0 && bits (s &&& z)%2==0
-- Row-major vertices of the actual 3×2 half-grid. The seam is its first column.
def halfEdges : List (Nat × Nat) := [(0,1),(2,3),(4,5),(0,2),(1,3),(2,4),(3,5)]
def scaled (v : Array Nat) : Array Nat := Id.run do
  let mut f:=v
  for i in [0,2,4] do
    let a:=f
    f:=tab fun p => (if (p%64).testBit i then 1 else 2) * a[p]!
  for (i,j) in halfEdges do
    let a:=f
    f:=tab fun p =>
      let z:=p%64
      if z.testBit i=z.testBit j then
        5*a[p]! + 3*a[p ^^^ ((2^i+2^j)*64)]!
      else 4*a[p]!
  for i in List.range 6 do
    let a:=f
    f:=tab fun p =>
      if (p/64).testBit i then 3*a[p]! else 5*a[p]!+4*a[p ^^^ 2^i]!
  return f

def compare (k lo hi : Nat) (file : String) : Bool := Id.run do
  let weights:=((file.trim.splitOn " ").map String.toNat!).toArray
  let mut vec:=Array.mkEmpty 4096
  let mut j:=0
  for p in List.range 4096 do
    if keep k (p/64) (p%64) then
      if j≥weights.size || weights[j]! = 0 then return false
      vec:=vec.push weights[j]!
      j:=j+1
    else vec:=vec.push 0
  if j != weights.size then return false
  let out:=scaled vec
  let scale:=4^6*8^7*2^3
  return (List.range 4096).all fun p =>
    if vec[p]! == 0 then true else
    lo*(scale*vec[p]!)≤10^8*out[p]! && 10^8*out[p]!≤hi*(scale*vec[p]!)

-- Each interval encloses the Perron root of the corresponding principal submatrix.
-- At cutoff 6 this is the whole even/even block and its root is the true free root.
def verify := [((0,112758923),112758924),((2,188500527),188500528),
    ((4,202296963),202296964),((6,202480303),202480304)].zip files |>.all
    (fun (((k,lo),hi),s) => compare k lo hi s)
theorem intervals : verify=true := by native_decide
end Mirror37Bounds

