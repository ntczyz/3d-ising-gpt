import ForkTrain144

namespace SignedTrain144Interval

/-- Rational boxes. All zero-denominator exclusions are checked separately below. -/
structure Box where
  lo : ℚ
  hi : ℚ
  deriving Inhabited
def pt (x : ℚ) : Box := ⟨x,x⟩
def plus (x y : Box) : Box := ⟨x.lo+y.lo,x.hi+y.hi⟩
def neg (x : Box) : Box := ⟨-x.hi,-x.lo⟩
def sub (x y : Box) := plus x (neg y)
def times (x y : Box) : Box :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def quot (x y : Box) : Box := times x ⟨1/y.hi,1/y.lo⟩
def nz (x : Box) : Bool := x.hi<0 || 0<x.lo
def absUp (x : Box) := max (abs x.lo) (abs x.hi)
def grid (i : ℕ) : Box := ⟨(i:ℚ)/10^25,((i:ℚ)+1)/10^25⟩
def er : Array Box := #[322845671639466362428033,601568904137434038370353,
  10048650729983099599201613].map grid
def od : Array Box := #[93534065638942366384506,1562399835657593172795382,
  2911270738703464460820111].map grid
def oneE : Array Box := #[451586535637261133881990,10023653464362738866118009].map grid
def t : ℚ := 109/500
def horner (p : Array ℚ) (x : ℚ) := p.foldl (fun y c => x*y+c) 0
def signs (p : Array ℚ) (r : Array Box) :=
  r.all fun i => horner p i.lo * horner p i.hi < 0

def Ep : Array ℚ := #[976562500000000000000000000,-1071588408765625000000000000,
  92610674986144875000000000,-1905847478287529729026599]
def Op : Array ℚ := #[488281250000000000000000000000,-223008039062500000000000000000,
  24252976176046606009875000000,-207737375133340740463899291]
def oneEp : Array ℚ := #[62500000000,-65470250000,2829091839]

abbrev V := Array Box
abbrev M := Array V
def scale (c : Box) (x : V) := x.map (times c)
def rows (m : M) (d : Array ℚ) := (Array.range m.size).map fun i => scale (pt d[i]!) m[i]!
def X : M := (#[#[1,2*t,t^2],#[t,1+t^2,t],#[t^2,2*t,1]] : Array (Array ℚ)).map
  (fun row => row.map pt)
def E := rows X #[1,t^2,t^2]
def O := rows X #[t,t,t^3]
def G := rows X #[1,2,1]
def crossEigen (m : M) (r : Box) : V := Id.run do
  let row (i : ℕ) := (Array.range 3).map (fun j => sub (m[i]!)[j]! (if i=j then r else pt 0))
  let u := row 0
  let v := row 1
  return (Array.range 3).map fun i =>
    let j := (i+1)%3
    let k := (i+2)%3
    sub (times u[j]! v[k]!) (times u[k]! v[j]!)
def dot (x y : V) := (Array.range x.size).foldl (fun a j => plus a (times x[j]! y[j]!)) (pt 0)
def ip (x y : V) := dot x (G.map (fun row => dot row y))
def mult (p q : V) : V := Id.run do
  let mut o := Array.mkArray (p.size+q.size-1) (pt 0)
  for i in [:p.size] do
    for j in [:q.size] do o := o.set! (i+j) (plus o[i+j]! (times p[i]! q[j]!))
  return o
def rho := er[2]!
def b := quot er[0]! rho
def aa := od.map (fun x => quot x rho)
def v := crossEigen E rho
def h := crossEigen E er[0]!
def qs := od.map (crossEigen O)
def cs := qs.map (fun q => quot (times (ip v q) (ip q h)) (ip q q))
def weight := quot (times (ip v qs[0]!) (ip v qs[0]!)) (times (ip v v) (ip qs[0]! qs[0]!))
def numer : V := (Array.range 3).foldl (fun acc i =>
  let a := aa[i]!
  let term := (Array.range 3).foldl (fun p j => if i=j then p else
    let d := aa[j]!
    mult p #[neg d,plus b (times d d),neg (times d b)])
    (scale (times cs[i]! a) #[pt 1,times (pt (-2)) a,b])
  Array.zipWith acc term plus) (Array.mkArray 7 (pt 0))

theorem eigen_root_brackets : signs Ep er && signs Op od && signs oneEp oneE = true := by
  native_decide

theorem certificate_denominators : 0<rho.lo ∧ 0<oneE[1]!.lo ∧
    0<(ip h h).lo ∧ 0<(ip v v).lo ∧ (qs.all (fun q => 0<(ip q q).lo))=true ∧
    nz numer[5]! = true := by native_decide

theorem signed_extremes :
    let singles := #[t-t^2,t+t^2].map (fun x => quot (pt x) oneE[1]!)
    0 < b.lo ∧ b.hi < (quot oneE[0]! oneE[1]!).lo ∧
    b.hi < (quot er[1]! rho).lo ∧ aa[0]!.lo>0 ∧ aa[0]!.hi<t ∧
    (singles.all fun a => aa[0]!.hi<a.lo && a.hi<1)=true ∧
    aa[0]!.hi<aa[1]!.lo ∧ aa[1]!.hi<aa[2]!.lo ∧ aa[2]!.hi<1 ∧
    (1/50000:ℚ) < weight.lo ∧ 3000 < 1/(aa[0]!.hi*b.hi) := by native_decide

theorem monic_quartic_bounds :
    let a := numer
    absUp (quot a[1]! a[5]!)<1000 ∧ absUp (quot a[2]! a[5]!)<3300 ∧
    absUp (quot a[3]! a[5]!)<1200 ∧ absUp (quot a[4]! a[5]!)<105 := by native_decide

theorem quartic_positive_218 (a b c d z : ℝ)
    (ha : -1000≤a) (hb : -3300≤b) (hc : -1200≤c) (hd : -105≤d)
    (hz : 250≤z) : 0<z^4+d*z^3+c*z^2+b*z+a := by
  have z0 : 0≤z := by linarith
  have p0 : 0<(z-250)^4+895*(z-250)^3+295050*(z-250)^2+
      42209200*(z-250)+2189799000 := by
    have hn : 0≤z-250 := by linarith
    positivity
  nlinarith [mul_nonneg (show 0≤d+105 by linarith) (pow_nonneg z0 3),
    mul_nonneg (show 0≤c+1200 by linarith) (sq_nonneg z),
    mul_nonneg (show 0≤b+3300 by linarith) z0]

#print axioms eigen_root_brackets
#print axioms certificate_denominators
#print axioms signed_extremes
#print axioms monic_quartic_bounds
#print axioms quartic_positive_218
end SignedTrain144Interval
