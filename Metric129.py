import sympy as s
from itertools import product
ed=[(0,3),(1,4),(2,5),(0,1),(1,2),(3,4),(4,5)]
W=[sum(((t>>i)^(t>>j))&1==0 for i,j in ed) for t in range(64)]
A=s.Matrix(8,8,lambda i,j:sum(2**(W[i+8*j]+W[t]+6-(t^int(i+8*j)).bit_count()) for t in range(64)))
x=s.symbols("x")
P=A.charpoly(x).as_expr()
print(s.factor(P),A.det())
iv=[(s.floor(a),s.ceiling(b)) for (a,b),e in s.polys.polytools.intervals(P,eps=s.Rational(1,100))]
print(iv,float(A.det()**s.Rational(1,4)))
print(A)

from sympy import Poly
p=Poly(P,x)
d=int(A.det())
def twice(f):
    alt=f.compose(Poly(-x,x))
    t=f*alt
    return Poly(sum(t.nth(2*i)*x**i for i in range(f.degree()+1)),x)
h=twice(twice(p))
g=Poly(h.as_expr().subs(x,x**4),x).exquo(p)
q=Poly(sum(h.nth(i)*d**i*x**(32-4*i) for i in range(9)),x)
u,v,one=p.gcdex(q)
assert one==Poly(1,x,domain='QQ')
den=int(s.ilcm(*[i.q for i in u.all_coeffs()+v.all_coeffs()]))
U,V=[(f*den).set_domain(s.ZZ) for f in (u,v)]
print(len(str(den)),[f.degree() for f in (U,V)],[(f.degree(),e) for f,e in p.factor_list()[1]],int(A.det())%169)
def horner(f, variable="x"):
    expr=str(f.LC())
    for c in f.all_coeffs()[1:]:expr=f"(({expr}) * {variable} + ({c}))"
    return expr
lean = """import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Metric129
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
variable {F : Type} [Field F] [CharZero F]
"""
for name,poly in [('p',p),('h',h),('cofactor',g),('q',q),('u',U),('v',V)]:
    lean+=f"def {name} (x : F) : F := {horner(poly)}\n"
lean+=f"""def determinant : ℤ := {d}
theorem fourth (x : F) (hx : p x = 0) : h (x^4)=0 := by
  have e : h (x^4)=cofactor x * p x := by unfold h cofactor p; ring
  rw [e,hx,mul_zero]

def homogenize (x z : F) : F := {"+".join(f"({h.nth(i)}) * x^{32-4*i} * z^{i}" for i in range(9))}
theorem eqn (x y : F) (hy : p y=0) (hd : (x*y)^4=(determinant:F)) : q x=0 := by
  have a : q x = homogenize x (determinant:F) := by unfold q homogenize determinant; push_cast; ring
  have b : homogenize x ((x*y)^4) = x^32*h (y^4) := by unfold homogenize h; ring
  rw [a,←hd,b,fourth y hy,mul_zero]

theorem no_pair (x y : F) (hx : p x=0) (hy : p y=0) : (x*y)^4 ≠ (determinant:F) := by
  intro hd
  have a : u x * p x + v x * q x = ({den} : F) := by unfold u p v q; ring
  rw [hx, eqn x y hy hd] at a
  norm_num at a
end Metric129
"""
from pathlib import Path
Path(__file__).with_suffix(".lean").write_text(lean,encoding="utf-8")
declarations="""
-- Explicit integer weight: every aligned edge contributes 2, every other edge 1.
def edges : List (Nat × Nat) := [(0,3),(1,4),(2,5),(0,1),(1,2),(3,4),(4,5)]
def within (s : Nat) := (edges.filter fun e => s.testBit e.1 == s.testBit e.2).length
def amps : Array Int := (Array.range 64).map fun t =>
  ((List.range 64).map fun s => (2:Int)^(within t + within s +
    ((List.range 6).filter fun i => t.testBit i == s.testBit i).length)).sum

def laplace (M : Array Int) : Nat → Nat → List Nat → Int
  | 0, _, _ => 1
  | k+1, i, js => (js.enum.map (fun (r,j) => (-1:Int)^r * M[i+8*j]! *
      laplace M k (i+1) (js.erase j))).sum
def pencil (s : Int) : Array Int :=
  amps.mapIdx (fun ij a => (if ij.val%8=ij.val/8 then s else 0) - a)
def intP (x : Int) : Int := """+horner(p)+"""
theorem nine_physical_values : (List.range 9).all (fun k =>
    laplace (pencil k) 8 0 (List.range 8) == intP k) = true := by native_decide
theorem zero_is_det : intP 0 = determinant := by rfl
"""
Path(__file__).with_suffix(".lean").write_text(lean.replace('end Metric129',declarations+'\nend Metric129'),encoding="utf-8")

from Structure129 import block,det3,P
e=P([0,1]); pows=[e**k for k in range(21)]
AA=[[sum((pows[W[i+8*j]+W[t]+6-(t^(i+8*j)).bit_count()] for t in range(64)),P([])) for j in range(8)] for i in range(8)]
det=P([1]); adj=P([]); tr=P([])
for i,j in product([1,-1],repeat=2):
    m=block(AA,i,j)
    trace=sum((m[k][k] for k in range(len(m))),P([]))
    b=det3(m) if len(m)==3 else trace
    ca=sum((m[k][k]*m[l][l]-m[k][l]*m[l][k] for k in range(3) for l in range(k)),P([])) if len(m)==3 else P([1])
    adj=adj*b+det*ca
    det*=b
    tr+=trace
gap=tr**4*det**3-adj**4
co=list(gap(P([1,1])))
start=next(i for i,vv in enumerate(co) if vv)
print("trace gap", start,len(co),min(co[start:])>0,max(co[start:])<0)
