import ChargeScan144Data
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace ChargeScan144

abbrev PtLetter := ℕ × ℕ × ℕ
def decode (w : ℕ) : List PtLetter :=
  (List.range 9).filterMap fun i =>
    let k := (w >>> (2*i))%4
    if k=0 then none else some (i%3,i/3,k)

def normWord (pts : List PtLetter) : ℕ :=
  let xmin := pts.foldl (fun r p => min r p.1) 3
  let ymin := pts.foldl (fun r p => min r p.2.1) 3
  pts.foldl (fun r p => r + (p.2.2 <<< (2*((p.1-xmin)+3*(p.2.1-ymin))))) 0

def forms (w : ℕ) : List ℕ :=
  let pts := decode w
  ((List.range 8).map (fun d => normWord (pts.map fun p =>
    let (x,y) := if d%2=0 then (p.1,p.2.1) else (p.2.1,p.1)
    (if (d/2)%2=0 then x else 2-x,if d/4=0 then y else 2-y,p.2.2)))).eraseDups

def canonical (w : ℕ) := (forms w).foldl min (4^9)

def allCodes (pts : List ℕ) : List ℕ :=
  (List.range (4^pts.length)).map fun j =>
    pts.enum.foldl (fun v kp => v+(((j >>> (2*kp.1))%4) <<< (2*kp.2))) 0

def admitted (w : ℕ) : Bool :=
  let pts := decode w
  w != 0 && (pts.filter (fun p => p.2.2%2==1)).length%2==0 &&
    (pts.filter (fun p => p.2.2==3)).length%2==0

def exhaustive : Bool :=
  let pool := (allCodes [1,3,4,5,7] ++ allCodes [0,1,3,4]).filter admitted
  let needed := (pool.map canonical).eraseDups
  let supplied := reps.toList.map canonical
  supplied.length==75 && needed.length==75 && needed.all supplied.contains

def popAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n=0 then 0 else n%2+popAux k (n/2)
def pop (n : ℕ) := popAux 64 n

/-- One bit per site on the 8×8 local test board. Its origin is (-2,-2).
F is nonempty and fits the central 3×3. Every contributing translate
therefore has its lower-left corner in board coordinates 0 through 4. -/
def masks (w : ℕ) : ℕ × ℕ :=
  (decode w).foldl (fun bc p =>
    let bit := (1:ℕ) <<< (p.1+8*p.2.1)
    (bc.1+(p.2.2%2)*bit,bc.2+(p.2.2/2)*bit)) (0,0)

def placements (w : ℕ) : List (ℕ×ℕ) :=
  (forms w).bind fun code =>
    let bc := masks code
    (List.range 25).map fun n =>
      let k := n%5+8*(n/5)
      (bc.1 <<< k,bc.2 <<< k)

abbrev Term := ℕ × ℕ × ℕ
def terms (f : ℕ) (ps : List (ℕ×ℕ)) : List Term :=
  ps.filterMap fun bc =>
    let changed := f ^^^ bc.2
    if (changed &&& bc.1)!=changed then none else
      let j := pop changed
      some (bc.1,j%2,(77^(pop bc.1-j)*26^j)%101)

def qPower (f spins : ℕ) : ℕ :=
  let d := (List.range 64).foldl (fun d i =>
    if ((f >>> i)%2)==0 then d else
      [i-1,i+1,i-8,i+8].foldl (fun d k =>
        if ((f >>> k)%2)==1 then d else
        d+if ((spins >>> i)%2)==((spins >>> k)%2) then 1 else 99) d) 0
  (69^(d%100))%101

def entry (spins qd : ℕ) (ts : List Term) : ℕ :=
  ts.foldl (fun r v =>
    let sig := if (pop (spins &&& v.1))%2=0 then 1 else 100
    let ratio := if v.2.1=0 then 102-qd else 1+qd
    (r+sig*ratio*v.2.2)%101) 0

def physical : Bool := Id.run do
  let ps := reps.map placements
  let mut check := true
  for f in (configs.toList.map Prod.fst).eraseDups do
    let cols := ps.map (terms f)
    for i in [0:configs.size] do
      let (g,s) := configs[i]!
      if g=f then
        let q := qPower f s
        check := check && cols.map (entry s q)==rows[i]!
  return check

set_option maxRecDepth 100000 in
theorem covers_basis : exhaustive=true := by native_decide

set_option maxRecDepth 100000 in
theorem real_lattice_rows : physical=true := by native_decide

def centralMask : ℕ := (List.range 9).foldl
  (fun m i => m+((1:ℕ) <<< (i%3+2+8*(i/3+2)))) 0

theorem finite_test_geometry :
    configs.all (fun s => (s.1 != 0) && (s.1 &&& centralMask)==s.1)=true := by native_decide

/-- If a translated width-three word contains a flipped point, the
lower-left corner is in the enumerated range on either coordinate. -/
theorem all_translations (corner offset point : ℤ)
    (ho : 0≤offset ∧ offset≤2) (hp : 2≤point ∧ point≤4)
    (touches : corner+offset=point) : 0≤corner ∧ corner≤4 := by omega

abbrev Space := Fin 75
def mat (a : Array (Array ℕ)) : Matrix Space Space (ZMod 101) :=
  fun i j => ((a[i.val]!)[j.val]! : ℕ)

set_option maxRecDepth 100000 in
theorem exact_inverse : mat invRows*mat rows=1 := by
  have h : ∀ i j : Space, (mat invRows*mat rows) i j=(1:Matrix Space Space (ZMod 101)) i j :=
    by native_decide
  exact Matrix.ext h

theorem determinant_nonzero : (mat rows).det≠0 := by
  intro h
  have rel := congrArg Matrix.det exact_inverse
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at rel
  exact (by decide : (0:ZMod 101)≠1) rel

#print axioms covers_basis
#print axioms real_lattice_rows
#print axioms exact_inverse
#print axioms determinant_nonzero
end ChargeScan144
