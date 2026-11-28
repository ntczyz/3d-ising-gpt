import Jet36
namespace Jet37
open Jet36
def offsets : List Int := [-6,-4,-2,0,2,4,6]
def jv (v : BTab) (l : Int) (n : Nat) := offsets.foldl (fun acc r =>
  (List.range (n+1)).foldl (fun s a => plus s (mul (single l r a) (bv v r (n-a)))) acc) []
def solve : Array Terms × Array Terms := Id.run do
  let mut v : BTab := [((0,0),one)]
  let mut den : Array Terms := #[one]
  for i in List.range 6 do
    let n:=i+1
    for l in [-6,-4,-2] do
      if l.natAbs ≤ n then
        let mut s:= jv v l (n-l.natAbs)
        for a in [1:n] do s:=plus s (mul (bv v l (n-a)) den[a]!) (-1)
        v:=((l,n),s)::v
    for l in [6,4,2] do
      if l.natAbs ≤ n then
        let mut s:Terms:=[]
        for a in List.range (n-l.natAbs+1) do s:=plus s (mul (bv v l (n-l.natAbs-a)) den[a]!)
        v:=((l,n),plus s (jv v l n) (-1))::v
    den:=den.push (jv v 0 n)
  let mut rows : Array Terms := #[]
  for n in List.range 7 do
    let mut r : Terms := []
    for d in offsets do
      for a in List.range (n+1) do r:=plus r (mul [([(a,d)],1)] (bv v d (n-a)))
    for i in List.range n do r:=plus r (mul rows[i]! den[n-i]!) (-1)
    rows:=rows.push r
  let mut gram := #[]
  for d in [-2,2] do
    for n in [2:5] do
      let mut p : Terms := []
      for a in List.range (n-1) do
        let vt := (bv v d (n-a)).map fun (w,c) => (w.reverse.map (fun (h,j) => (h,-j)),c)
        p:=plus p (mul rows[a]! vt)
      gram:=gram.push p
  return (rows,gram)

theorem all_terms : solve.1.map List.length=#[1,2,7,21,76,265,979] ∧
    solve.2.map List.length=#[1,3,12,1,4,18] := by native_decide

theorem right_quotient {R : Type*} [Ring R] (n u v w x y z a b c d e f : R) :
    (n-u*f-v*e-w*d-x*c-y*b-z*a)+u*f+v*e+w*d+x*c+y*b+z*a=n := by abel

theorem norm_sixth (a b c d e f g : ℤ) :
    a*g+b*f+c*e+d*d+e*c+f*b+g*a=2*a*g+2*b*f+2*c*e+d^2 := by ring
theorem gram_sixth (a b c : ℤ) : a*c+b*b+c*a=2*a*c+b^2 := by ring
end Jet37
