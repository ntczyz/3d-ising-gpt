import Feedback35

namespace Jet36
abbrev Step := Nat × Int
abbrev Word := List Step
abbrev Terms := List (Word × Int)
def insert (w : Word) (v : Int) : Terms → Terms
  | [] => if v=0 then [] else [(w,v)]
  | (u,z)::r => if u=w then (if z+v=0 then r else (u,z+v)::r)
      else (u,z)::insert w v r
def plus (s t : Terms) (f : Int := 1) := t.foldl (fun a i => insert i.1 (i.2*f) a) s
def mul (s t : Terms) : Terms := s.foldl (fun a i =>
  t.foldl (fun b j => insert (i.1++j.1) (i.2*j.2) b) a) []
def one : Terms := [([],1)]
def single (l r : Int) (n : Nat) : Terms :=
  let h : Int := n+(r-l)/2
  if h<0 ∨ 2*h<(r-l).natAbs then [] else
  if h=0 then (if l=r then one else []) else [([(h.toNat,r-l)],(-1)^h.toNat)]
def offsets : List Int := [-4,-2,0,2,4]
abbrev BTab := List ((Int × Nat) × Terms)
def bv (v : BTab) (d : Int) (n : Nat) : Terms := (v.lookup (d,n)).getD []
def jv (v : BTab) (l : Int) (n : Nat) := offsets.foldl (fun acc r =>
  (List.range (n+1)).foldl (fun s a => plus s (mul (single l r a) (bv v r (n-a)))) acc) []
def solve : Array Terms × Array Terms := Id.run do
  let mut v : BTab := [((0,0),one)]
  let mut den : Array Terms := #[one]
  for i in List.range 4 do
    let n:=i+1
    for l in [-4,-2] do
      if l.natAbs ≤ n then
        let mut s:= jv v l (n-l.natAbs)
        for a in [1:n] do s:=plus s (mul (bv v l (n-a)) den[a]!) (-1)
        v:=((l,n),s)::v
    for l in [4,2] do
      if l.natAbs ≤ n then
        let mut s:Terms:=[]
        for a in List.range (n-l.natAbs+1) do s:=plus s (mul (bv v l (n-l.natAbs-a)) den[a]!)
        v:=((l,n),plus s (jv v l n) (-1))::v
    den:=den.push (jv v 0 n)
  let mut rows : Array Terms := #[]
  for n in List.range 5 do
    let mut r : Terms := []
    for d in offsets do
      for a in List.range (n+1) do r:=plus r (mul [([(a,d)],1)] (bv v d (n-a)))
    for i in List.range n do r:=plus r (mul rows[i]! den[n-i]!) (-1)
    rows:=rows.push r
  let gram:=#[-2,2].map (fun d =>
    mul rows[0]! ((bv v d 2).map fun (w,c) => (w.reverse.map (fun (h,j) => (h,-j)),c)))
  return (rows,gram)
theorem count_terms : solve.1.map List.length=#[1,2,7,21,76] ∧
    solve.2.map List.length=#[1,1] := by native_decide

-- Coefficient of the formal right quotient u(t)W(t)=b(t), with W₀=1.
theorem fourth_quotient {R : Type*} [Ring R] (b x₀ x₁ x₂ x₃ w₁ w₂ w₃ w₄ : R) :
  let x₄:=b-x₃*w₁-x₂*w₂-x₁*w₃-x₀*w₄
  x₄+x₃*w₁+x₂*w₂+x₁*w₃+x₀*w₄=b := by dsimp; abel
-- The order-four Gram inverse is I−t⁴Z when the Gram matrix is I+t⁴Z.
theorem inverse_leading {R : Type*} [Ring R] (z : R) :
    (1+z)*(1-z)=1-z*z := by rw [add_mul,one_mul,mul_sub,mul_one]; abel
theorem fourth_contraction (a b c d e : ℤ) :
    a*e+b*d+c*c+d*b+e*a=2*a*e+2*b*d+c^2 := by ring

end Jet36

