import Six41
namespace Perron41
structure Box where
  l : Int
  u : Int
deriving Inhabited
def point (x : Int) : Box := ⟨x,x⟩
instance : Add Box := ⟨fun a b => ⟨a.l+b.l,a.u+b.u⟩⟩
instance : Neg Box := ⟨fun a => ⟨-a.u,-a.l⟩⟩
instance : Sub Box := ⟨fun a b => a+ -b⟩
instance : Mul Box := ⟨fun a b =>
  ⟨min (min (a.l*b.l) (a.l*b.u)) (min (a.u*b.l) (a.u*b.u)),
    max (max (a.l*b.l) (a.l*b.u)) (max (a.u*b.l) (a.u*b.u))⟩⟩
def scale : Nat := 2^150
def enclose (lo hi : Array Nat) (i : Nat) : Box :=
  ⟨Int.ofNat (lo[i]!*scale/lo[0]!), Int.ofNat ((hi[i]!*scale+hi[0]!-1)/hi[0]!)⟩
def ids := Array.range 512
def gate (p q : Nat) (v : Array Nat) (e : Nat) :=
  ids.map fun i => q*v[i]! + p*v[i ^^^ e]!
def vertical (diag v : Array Nat) := ids.map fun i => v[i]!*diag[i]!
def iterate (p q : Nat) (diag : Array Nat) : Nat → Array Nat → Array Nat
  | 0, v => v
  | n+1, v => iterate p q diag n (vertical diag (Collective39.floorEdges.foldl (gate p q) v))
def endpoints (p q : Nat) : Array Box := Id.run do
  let diag := ids.map fun i => p^(Collective39.pop i)*q^(9-Collective39.pop i)
  let lo := iterate p q diag 20 ((Array.mkArray 512 0).set! 0 1)
  let hi := iterate p q diag 20 (ids.map fun i => if Collective39.pop i % 2=0 then 1 else 0)
  return ids.map (enclose lo hi)

def pfa (a : Nat → Nat → Box) : Nat → List Nat → Box
  | _, [] => point 1
  | 0, _::_ => point 0
  | n+1, i::xs => ((xs.zip (List.range xs.length)).map fun (j,k) =>
      let v := a i j*pfa a n (xs.eraseIdx k)
      if k%2=0 then v else -v).foldl (·+·) (point 0)
def ds (c : List Nat → Box) (i j : Nat) :=
  let v := c (Six41.sites.filter (fun k => k != i && k != j))
  if (i+j+1)%2=0 then v else -v
def fails (c l r h : Box) := decide ((c*c+c*l*r-l*l*h).u<0 ∨ (c+c+l*r).u<0)
def ruled (v : Array Box) (o : List Nat) : Bool := Id.run do
  let m := fun (s : List Nat) => v[(s.map fun i => 2^o[i]!).sum]!
  let a := fun i j => m [i,j]
  let n := point (scale : Nat)
  let b := ds (fun s => n*m s - pfa a 2 s)
  let h := pfa b 3 Six41.sites
  if h.u<0 then return true
  if h.l≤0 then return false
  let r := n*n*m Six41.sites-pfa a 3 Six41.sites-((Six41.sites.map fun i =>
    ((Six41.sites.filter (fun j => i<j)).map fun j => a i j * b i j).foldl (·+·) (point 0)).foldl (·+·) (point 0))
  let adj := ds (pfa b 2)
  let aa := (Array.range 36).map fun j => h*a (j/6) (j%6)
  let dd := (Array.range 36).map fun j => adj (j/6) (j%6)
  let A := fun i j => aa[6*i+j]!
  let D := fun i j => dd[6*i+j]!
  if Six41.sites.any (fun i => Six41.sites.any (fun j => i<j && fails (A i j) (D i j) r h)) then return true
  return (List.range 64).any fun mask =>
    match Six41.subset mask with
    | [i,j,k,l] => [(i,j,k,l),(i,l,j,k)].any fun (x,y,z,w) =>
        let c0 := A x y*A z w-A i k*A j l
        let c1 := A x y*D z w+D x y*A z w-A i k*D j l-D i k*A j l
        let c2 := D x y*D z w-D i k*D j l
        fails (c0+c2*h) (c1+c2*r) r h
    | _ => false
def checkAll (p q : Nat) :=
  let v := endpoints p q
  let orders := ([1,2,5,4,3] : List Nat).permutations.filter (fun xs => xs[0]!<xs[4]!)
  orders.length==60 && orders.all fun xs => ruled v (0::xs)
theorem two_perron_boxes : (checkAll 7 32 && checkAll 1 2) = true := by native_decide
end Perron41




namespace Perron41
-- Monotonicity in all positive edge couplings lets two endpoint runs
-- bracket all temperatures between them. Use the lower free and upper wired values.
def intervalCritical : Bool := Id.run do
  let lo := endpoints 2180945522 (10^10)
  let hi := endpoints 2180945523 (10^10)
  let hull := (Array.range 512).map fun i => Box.mk (lo[i]!).l (hi[i]!).u
  let orders := ([1,2,5,4,3] : List Nat).permutations.filter (fun xs => xs[0]!<xs[4]!)
  return orders.length==60 && orders.all fun xs => ruled hull (0::xs)
theorem temperature_window : intervalCritical = true := by native_decide
end Perron41
