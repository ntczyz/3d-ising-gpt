import LocalBond147

namespace Excursion148Table
open LocalBond147

-- A, B are K₁ and K₂ on the true square grid. X = Φ₂, C=T₂, Y=Φ₃, Z=T₃.
def a (k x y : Nat) : Int :=
  if x==y then 0 else count [x,y] k

def a2 (x y : Nat) : Int := a 2 x y

def share (p q : PairSite) : Option PairSite :=
  if p==q then none
  else if p.1==q.1 then some (p.2,q.2)
  else if p.1==q.2 then some (p.2,q.1)
  else if p.2==q.1 then some (p.1,q.2)
  else if p.2==q.2 then some (p.1,q.1) else none

def overlapEntry (p q : PairSite) (i : Nat) : Int :=
  if i==0 then insertion p q 1 else
  if i==1 then insertion p q 2 else
  match share p q with
  | none => if i==2 && p==q then -8 else 0
  | some (y,z) =>
    match i with
    | 2 => a2 y z - 2*a 1 p.1 p.2*a 1 q.1 q.2
    | 3 => a2 y z
    | 4 => 2*((hood y).foldl (fun r t => r+a2 t z) 0
         - a 1 p.1 p.2*a2 q.1 q.2 - a 1 q.1 q.2*a2 p.1 p.2)
    | _ => a 3 y z

def paths : List Int := Id.run do
  let sites := basis.toArray
  let N := sites.size
  let mut table := #[]
  for k in List.range 6 do
    let mut mat := #[]
    for p in sites do
      for q in sites do
        mat := mat.push (overlapEntry p q k)
    table := table.push mat
  let mut answer := []
  for word in [[1,2],[1,3],[0,0,2],[0,0,3],[0,2,0],[0,3,0],[0,4],[0,5]] do
    let mut v := sites.map (fun p => if p=base then (1:Int) else 0)
    for k in word do
      let mut w := Array.mkArray N (0 : Int)
      for i in List.range N do
        if v[i]! != 0 then
          for j in List.range N do
            w := w.set! j (w[j]!+v[i]!*table[k]![i*N+j]!)
      v := w
    for i in List.range N do
      if sites[i]! = base then answer := answer ++ [v[i]!]
  return answer

-- In addition to the eight contractions, count (Ka)_b at order three
-- and (a²)_xx at order four from the paths on the same square lattice.
def ka3 : Int :=
  basis.foldl (fun r p => r+insertion base p 0*a 3 p.1 p.2+
    insertion base p 1*a 2 p.1 p.2+insertion base p 2*a 1 p.1 p.2) 0

def loop4 : Int :=
  (List.range 90).foldl (fun r y => r+2*a 1 base.1 y*a 3 base.1 y+(a2 base.1 y)^2) 0

def stars : List (List Nat) := [base,base.swap].bind fun p =>
  let leaves := (hood p.1).filter (· != p.2)
  leaves.bind fun z =>
    (leaves.filter (z < ·)).map fun t => [p.1,p.2,z,t]

def starOverlap : Int := stars.foldl (fun r U => r+basis.foldl (fun s q =>
    if U.contains q.1 && U.contains q.2 then
      let other := U.filter (fun x => x != q.1 && x != q.2)
      s-2*insertion base q 1*count other 1
    else s) 0) 0

theorem contractions :
    paths=[30,30,-28,40,-28,20,40,12] ∧ ka3=17 ∧ loop4=36 ∧
      stars.length=6 ∧ starOverlap = -24 := by native_decide

-- The third and fourth order scalar contractions now need only integer arithmetic.
theorem combine (n c₂ c₃ : ℤ) :
    let ll := -2*(17+2)
    let vl := 2+(42+30+30)+(-24-28+20+42+40+12)
    let vvl := 112-28+40+84
    let vlv := 112-28+20+84
    let vp := 4+30+60+40+24
    let vvp := -28+80+168
    let vpv := -28+40+168
    let d := 2*ll+2*vl+24+2*36-2*vp-vpv
    let vd := 2*vl+vvl+vlv-vp-vvp-vpv-224
    2*(ll+n*vl+c₂*vvl+c₃*112)+n*d+2*c₂*vd+3*c₃*(-28)=
       -76+188*n+308*c₂+140*c₃ := by
  dsimp
  ring

#print axioms contractions
#print axioms combine
end Excursion148Table
