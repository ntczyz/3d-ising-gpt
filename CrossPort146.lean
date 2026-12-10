import Mathlib.Data.Real.Basic

namespace CrossPort146

structure H where
  cols : Nat
  -- Endpoint columns, horizontal axis (false = x, true = y).
  edges : List (Nat × Nat × Bool)
  loop0 : Bool := false

def star (kx ky : Nat) : H :=
  ⟨1+kx+ky,(List.range (kx+ky)).map (fun i => (0,i+1,decide (kx≤i))),false⟩
def square (xx yy : Bool) : H :=
  if !xx && !yy then star 1 1 else
  ⟨4,[(0,1,false),(0,2,true)] ++ (if xx then [(2,3,false)] else []) ++
    (if yy then [(1,3,true)] else []),xx && yy⟩

def bit (i : Nat) := 2^i
def vbit (c h : Nat) := bit (3*c+h)
def hbit (g : H) (i h : Nat) := bit (3*g.cols+4*i+h)
def basis (g : H) : List Nat :=
  (g.edges.enum.bind fun (i,(a,b,_)) => (List.range 3).map fun h =>
    vbit a h + vbit b h + hbit g i h + hbit g i (h+1)) ++
  (if g.loop0 then [g.edges.enum.foldl (fun n e => n+hbit g e.1 0) 0] else [])
def masks (g : H) := (basis g).foldl
    (fun (xs : List Nat) e => xs ++ xs.map (fun i => i ^^^ e)) [0]
def hids (g : H) (k : Bool) : List Nat :=
  g.edges.enum.bind fun (i,(_,_,s)) =>
    if k==s then (List.range 4).map (fun h=>3*g.cols+4*i+h) else []

abbrev Poly := Array Int
def zero : Poly := Array.mkArray 4096 0
def deg (k : Nat) := k%16+(k/16)%16+k/256
def idx (x y z : Nat) := x+16*y+256*z
def term (k : Nat) (c : Int) := zero.set! k c
def cnt (n : Nat) (bits : List Nat) := (bits.filter fun i=>n.testBit i).length
def source (cycles xs ys zs : List Nat) (src : Nat) : Poly := Id.run do
  let mut p := zero
  for g in cycles do
    let e := g ^^^ src
    let x:=cnt e xs
    let y:=cnt e ys
    let z:=cnt e zs
    if x+y+z≤14 then
      let j:=idx x y z
      p:=p.set! j (p[j]!+1)
  return p

def activeKeys (p : Poly) : List Nat :=
  (List.range 4096).filter fun k=>p[k]! != 0
def addmul (v p q : Poly) (s : Int) : Poly := Id.run do
  let entries := activeKeys q
  let mut a := v
  for i in activeKeys p do
    for j in entries do
      if deg i + deg j ≤ 14 then
        a:=a.set! (i+j) (a[i+j]!+s*p[i]!*q[j]!)
  return a

def obs (g : H) : Poly := Id.run do
  let cyc := masks g
  let xs := hids g false
  let ys := hids g true
  let zs := List.range (3*g.cols)
  let u := ((List.range 8).map (source cyc xs ys zs)).toArray
  let d:=addmul (term 0 (-1)) u[0]! u[0]! 1
  let mut a:=addmul zero u[0]! u[5]! 1
  a:=addmul a u[1]! u[4]! (-1)
  a:=addmul a u[3]! u[6]! 1
  a:=addmul a u[7]! u[2]! (-1)
  -- Repeated substitution Q = Delta - Q*(D²-1), ord(D²-1)≥4.
  let original:=a
  for _ in List.range 3 do a:=addmul original a d (-1)
  return a

def verify (w : List (Int × Poly)) (d k₁ : Nat) (a₁ : Int)
    (k₂ : Nat := 4095) (a₂ : Int := 0) (k₃ : Nat := 4095) (a₃ : Int := 0) : Bool :=
  (List.range 4096).all fun k =>
    deg k > d || ((w.foldl (fun a (c,p) => a+c*p[k]!) 0) ==
      ((if k=k₁ then a₁ else 0)+(if k=k₂ then a₂ else 0)+(if k=k₃ then a₃ else 0)))

/-- All degrees up to the displayed leading degree are inspected. -/
theorem physicalFourArms :
    verify [(1,obs (star 2 2))] 8 (idx 4 0 4) 4 (idx 2 2 4) 16 (idx 0 4 4) 4
      = true := by native_decide

theorem physicalThreeSwitch :
    verify [(1,obs (star 2 1)),(-1,obs (star 2 0)),(-2,obs (star 1 1)),
      (2,obs (star 1 0)),(1,obs (star 0 1)),(-1,obs (star 0 0))]
      12 (idx 4 2 6) (-72) = true := by native_decide

theorem physicalFourSwitch :
    verify [(1,obs (star 2 2)),(-2,obs (star 2 1)),(-2,obs (star 1 2)),
      (1,obs (star 2 0)),(4,obs (star 1 1)),(1,obs (star 0 2)),
      (-2,obs (star 1 0)),(-2,obs (star 0 1)),(1,obs (star 0 0))]
      14 (idx 4 4 6) (-144) = true := by native_decide

theorem squareGain :
    verify [(1,obs (square true true)),(-1,obs (square false false))]
      10 (idx 2 4 4) 24 (idx 4 2 4) 24 = true := by native_decide

theorem squareMixed :
    verify [(1,obs (square true true)),(-1,obs (square true false)),
      (-1,obs (square false true)),(1,obs (square false false))]
      10 (idx 2 4 4) 12 (idx 4 2 4) 12 = true := by native_decide

#print axioms physicalFourArms
#print axioms physicalThreeSwitch
#print axioms physicalFourSwitch
#print axioms squareGain
#print axioms squareMixed

abbrev Site := Int × Int × Int
def port (j : Int) : Site := (0,0,j)
def nbr (p : Site) : List Site :=
  let (x,y,z):=p
  [(x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),(x,y,z+1),(x,y,z-1)]
def neighbors (p q : Site) : Bool := (nbr p).contains q
def dir (p q : Site) : Nat :=
  if p.1 != q.1 then 1 else if p.2.1 != q.2.1 then 16 else 256
def ntail (target : Site) (forbid : List Site) (p : Site) (used : List Site) :
    Nat → List (List Site)
  | 0 => if p=target then [p::used] else []
  | k+1 => (nbr p).bind fun w =>
      if p=w || used.contains w || forbid.contains w then []
      else ntail target forbid w (p::used) k
def routes (i : Nat) (j : Nat) : List (List Site) :=
  ntail (port (i+2 : Nat)) (if i=0 then [port 1,port 3] else [port 0,port 2])
    (port i) [] j
def walkcode : List Site → Nat
  | p::(q::xs) => dir p q + walkcode (q::xs)
  | _ => 0
def privateChords : List Site → List Nat
  | p::xs => (xs.drop 1 |>.filterMap (fun q =>
      if neighbors p q then some (2*dir p q) else none)) ++ privateChords xs
  | [] => []
def crossChords (a b : List Site) : List Nat :=
  a.bind fun p => b.filterMap fun q => if neighbors p q then some (2*dir p q) else none
def routeSum (l m : Nat) (correction : Bool) : Poly := Id.run do
  let mut a:=zero
  let rhs:=routes 1 m
  for p in routes 0 l do
    for q in rhs do
      if !(p.any (fun v => q.contains v)) then
        let k:=walkcode p+walkcode q
        if correction then
          for e in privateChords p ++ privateChords q do
            a:=a.set! (k+e) (a[k+e]!+2)
          for e in crossChords p q do a:=a.set! (k+e) (a[k+e]!-2)
        else a:=a.set! k (a[k]!+2)
  return a
def hterms (lst : List (Nat × Int)) : Poly :=
  lst.foldl (fun (acc : Poly) e => acc.set! e.1 (acc[e.1]!+e.2)) zero
def ambientLong := hterms
  [(idx 0 4 6,8),(idx 0 6 4,24),(idx 2 2 6,32),(idx 2 4 4,432),
   (idx 4 0 6,8),(idx 4 2 4,432),(idx 6 0 4,24)]
def ambientCorrection := hterms
  [(idx 0 4 6,-12),(idx 0 6 4,-8),(idx 2 2 6,-48),(idx 2 4 4,-16),
   (idx 4 0 6,-12),(idx 4 2 4,-16),(idx 6 0 4,-8)]
theorem trueGridEight :
    routeSum 4 4 false = hterms [(idx 4 0 4,4),(idx 2 2 4,16),(idx 0 4 4,4)] := by
  native_decide
theorem trueGridLong :
    (routeSum 4 6 false).zipWith (routeSum 6 4 false) (·+·) = ambientLong := by
  native_decide
theorem trueGridCorrection : routeSum 4 4 true = ambientCorrection := by native_decide

def minimalPairs : List (List Site × List Site) :=
  (routes 0 4).bind fun p => (routes 1 4).filterMap fun q =>
    if p.any (fun v => q.contains v) then none else some (p,q)
def directedInterior (xs : List Site) :=
  xs.foldl (fun c p => c+((nbr p).filter (fun q => xs.contains q)).length) 0
def directedExterior (xs : List Site) :=
  xs.foldl (fun c p => c+((nbr p).filter (fun q => !(xs.contains q))).length) 0

/-- Internal edges occur twice and boundary edges once. Each of the twelve
    possible isolated pairs therefore touches 26/2 + 34 = 47 edges. -/
theorem isolationCount :
    minimalPairs.length = 12 ∧
    (minimalPairs.all fun pq =>
      let xs:=pq.1++pq.2
      xs.length==10 && directedInterior xs==26 && directedExterior xs==34) = true := by
  native_decide

theorem ambientMass :
    (ambientLong.foldl (·+·) 0, ambientCorrection.foldl (·+·) 0) = (960,-120) := by
  native_decide

#print axioms trueGridEight
#print axioms trueGridLong
#print axioms trueGridCorrection
#print axioms isolationCount
#print axioms ambientMass

end CrossPort146
