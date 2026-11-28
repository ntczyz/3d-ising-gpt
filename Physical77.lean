import Spectrum77
namespace Physical77
open Certificate77 Spectrum77

def edges := ((List.range 12).filter (fun i => i%4 < 3)).map (fun i => 2^i+2^(i+1)) ++
  (List.range 8).map (fun i => 2^i+2^(i+4))
def cuts (s : Nat) := (edges.filter (fun e => Nat.land s e != 0 && Nat.land s e != e)).length
def reflectMask (s : Nat) (h v : Bool) := ((List.range 12).map (fun i =>
  if s.testBit i then 2^(4*(if v then 2-i/4 else i/4)+(if h then 3-i%4 else i%4)) else 0)).sum
def representative (s : Nat) := [false,true].all (fun h => [false,true].all (fun v =>
  let r := reflectMask s h v
  s ≤ r && s ≤ 4095-r))
theorem physical_dimension : ((List.range 4096).filter representative).length = 576 := by
  native_decide

-- Uniform two-state channel on each site, spin basis; independent of the source-basis generator.
def channel (p a b : UInt64) (start : Array UInt64) := Id.run do
  let mut z := start
  for i in [:12] do
    let half := 2^i
    for j in [:2048] do
      let k := (j/half)*(2*half)+j%half
      let x := z[k]!
      let y := z[k+half]!
      z := z.set! k ((a*x+b*y)%p)
      z := z.set! (k+half) ((b*x+a*y)%p)
  return z

def moments (prime : Nat) : V := Id.run do
  let p := prime.toUInt64
  let u := 5*23^(prime-2)%prime
  let ia := (prime+1)/2
  let a := ((1+u)*ia%prime).toUInt64
  let b := ((prime+1-u)*ia%prime).toUInt64
  let sc := (4096^(prime-2)%prime).toUInt64
  let wt := (Array.range 4096).map (fun s =>
    let d := cuts s
    (((1+u)^(17-d)*(prime+1-u)^d)%prime).toUInt64)
  let mut y := Array.mkArray 4096 (1 : UInt64)
  let mut out := Array.mkEmpty 1152
  for _ in [:576] do
    let z := channel p a b y
    let mut even := 0
    let mut odd := 0
    for i in [:4096] do
      let old := y[i]!
      let v := z[i]!
      let next := wt[i]!*v%p
      even := even+old*v
      odd := odd+next*v
      y := y.set! i next
    out := (out.push ((even*sc)%p).toNat).push ((odd*sc)%p).toNat
  return out

def checkPhysical (p : Nat) (fs : Array Factor) (bez : V × V) : Bool := Id.run do
  let product := fs.foldl (fun f g => conv p (f.size+g.f.size-1) f g.f) #[1]
  if product.size != 577 then return false
  let den := product.reverse
  let s := moments p
  let ns := conv p 1152 s den
  if !(ns.extract 576 1152).all (fun a => a==0) then return false
  let num := ns.extract 0 576
  let x := conv p 1152 num bez.1
  let y := conv p 1152 den bez.2
  return (Array.range 1152).all (fun i => (x[i]!+y[i]!)%p == (if i==0 then 1 else 0))

theorem physical1013 : checkPhysical 1013 fs1013 bez1013 = true := by native_decide
theorem physical1021 : checkPhysical 1021 fs1021 bez1021 = true := by native_decide
end Physical77
