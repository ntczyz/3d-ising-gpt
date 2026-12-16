import Walk188

/-! Independent inner-product computation with sparse Walsh masks.
The active graph is computed from the coordinates, without supplying the
number of spokes, the number of corners, or any target moment.
The conjugation uses the seven incident gates and the eta jet of orders 0,3,4. -/
namespace Star188
open Walk188

def sites : List Pt :=
  [a,b,(-1,0),(0,1),(0,-1),(2,0),(1,1),(1,-1),
   (-2,0),(3,0),(0,2),(0,-2),(1,2),(1,-2),(-1,1),(-1,-1),(2,1),(2,-1)]

def adj : List ℕ :=
  (List.range sites.length).bind fun i =>
    ((List.range sites.length).filter fun j =>
      decide (i < j) && ((near (sites.getD i a)).contains (sites.getD j a)))
    |>.map fun j => 2^i+2^j

def star := adj.filter fun e => (e &&& 3) != 0

/-- All k-element choices, returning their symmetric differences.
Equal resulting masks due to different choices retain multiplicity. -/
def choose : List ℕ → ℕ → List ℕ
  | _,0 => [0]
  | [],_+1 => []
  | e::es,k+1 => ((choose es k).map fun z => e ^^^ z) ++ choose es (k+1)

def pop (s : ℕ) := Pack188.pop 18 s
def two := choose adj 2
abbrev Vec := List (ℕ × ℤ)
def eta : List (ℕ × ℕ) :=
  (0,0)::(adj.map (fun x => (3,x)) ++
              ((two.filter fun s => pop s == 2).map fun s => (4,s)))

/-- For a right selection of j edges and an eta coefficient of degree i,
the diagonal L contributes two powers per occupied root. The remaining
power must be supplied by the left selection with sign (-1)^k. -/
def terms (r i s : ℕ) : Vec :=
  if i>r then [] else
  (List.range (r-i+1)).bind fun j =>
    (choose star j).bind fun y =>
      let z := y ^^^ s
      let d := i+j+2*Pack188.pop 2 z
      if d>r then [] else
      (choose star (r-d)).map fun x => (3 ^^^ x ^^^ z,(-1:ℤ)^(r-d))

def num (r : ℕ) := eta.bind (fun z => terms r z.1 z.2)
def row (h : ℕ) (v : Vec) : Vec := v.filter fun z => pop z.1 == h
def amp (v : Vec) (s : ℕ) : ℤ :=
  v.foldl (fun r z => if z.1=s then r+z.2 else r) 0
def dot (v w : Vec) : ℤ := v.foldl (fun r z => r + z.2*amp w z.1) 0
def move (es : List ℕ) (v : Vec) : Vec :=
  v.bind (fun z => es.map fun i => (z.1 ^^^ i,z.2))

def e : Vec := [(3,1)]
def compact (u : Vec) := ((u.map Prod.fst).eraseDups).map (fun i => (i,amp u i))
def v := compact (row 4 (num 2))
def d := row 4 (num 3) ++ (row 4 (move adj e)).map (fun z => (z.1,-z.2))
def g := row 4 (move adj v)
def l := row 2 (move adj v)
def direct := dot (num 4) v + (star.length:ℤ)*dot v v
def lowSource := row 2 (num 1)
def ve := direct + dot l (move adj e) - dot l lowSource - dot (move two e) v
def pairMove (u w : Vec) : ℤ :=
  u.foldl (fun r x => r + w.foldl (fun z y =>
    z + x.2*y.2*(two.count (x.1 ^^^ y.1):ℤ)) 0) 0
def X := dot d d + 2*ve
def Y := 2*dot g d + pairMove v v - dot l l
def Z := dot g g

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
theorem size : adj.length=25 ∧ star.length=7 := by decide
theorem lead : dot v v=24 := by decide
theorem linear : dot d d=104 ∧ dot g d = -120 := by decide
theorem second : direct=212 ∧ dot l (move adj e)=24 ∧ dot (move two e) v=20 := by decide
theorem source : dot l lowSource = -24 := by decide
theorem rawPair : pairMove v v = 88 := by decide
theorem down : dot l l=120 := by decide
theorem sameBand : Z=336 := by decide
theorem horiz : pairMove v v = 88 ∧ dot l l=120 ∧ Z=336 :=
  ⟨rawPair,down,sameBand⟩
theorem results : ve=240 ∧ X=584 ∧ Y= -272 ∧ Z=336 := by
  have h : ve=240 := by
    rw [ve,second.1,second.2.1,source,second.2.2]
    decide
  rw [X,Y,h,linear.1,linear.2,horiz.1,horiz.2.1,horiz.2.2]
  decide

theorem all_distances (n : ℝ) :
    (X:ℝ) + (n+3)*Y + (n+3)*(n+2)/2*Z = 168*n^2+568*n+776 := by
  rw [results.2.1,results.2.2.1,results.2.2.2]
  push_cast
  ring

#print axioms size
#print axioms lead
#print axioms linear
#print axioms second
#print axioms source
#print axioms horiz
#print axioms results
#print axioms all_distances
end Star188
