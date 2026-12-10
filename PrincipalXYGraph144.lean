import PrincipalXYBezout144
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
namespace PrincipalXYGraph144
open PrincipalXYBezout144 PrincipalXYPoly144
local instance : Inhabited Expr := ⟨.c 0⟩
def d3 (a b c : Array Expr) : Expr :=
  a[0]!*(b[1]!*c[2]!-b[2]!*c[1]!) - a[1]!*(b[0]!*c[2]!-b[2]!*c[0]!) +
  a[2]!*(b[0]!*c[1]!-b[1]!*c[0]!)
def cofactor (m : Array (Array Expr)) (j : ℕ) : Expr :=
  let ix := (Array.range 4).filter (· != j)
  let row (i : ℕ) := ix.map (fun s => (m[i]!)[s]!)
  (if j%2==0 then (1:Expr) else -1)*d3 (row 1) (row 2) (row 3)
def det (m : Array (Array Expr)) : Expr :=
  (Array.range 4).foldl (fun s j => s+(m[0]!)[j]!*cofactor m j) 0
/-- lambda I minus the actual symmetric transfer on occupied leaf counts 0,1,2,3. -/
def characteristic (t r : Expr) : Array (Array Expr) := #[
  #[r-1,-3*t^2,-3*t^3,-t^5],
  #[-t^2,r-2*t^4-t^2,-t^5-2*t^3,-t^5],
  #[-t^3,-t^5-2*t^3,r-2*t^4-t^2,-t^4],
  #[-t^5,-3*t^5,-3*t^4,r-t^4]]
def pauli (w : Array Expr) : Array (Array Expr) :=
  let a := w[0]!; let b := w[1]!; let c := w[2]!; let d := w[3]!
  #[#[a,4*a,3*b,-3*b],#[b,0,a+2*c,2*c-a],
    #[c,0,2*b+d,2*b-d],#[d,-4*d,3*c,-3*c]]
def char := det (characteristic .x .r)
def subdet := det (pauli ((Array.range 4).map (cofactor (characteristic .x .r))))
def comparedP := rootPE (Expr.x^2) Expr.r
def comparedJ : Expr := -16*Expr.x^7*jetE (Expr.x^2) Expr.r
theorem from_true_rows :
    compact char = compact comparedP ∧ compact subdet = compact comparedJ := by native_decide

/-- Every simultaneous root of the true eigenpolynomial and its Pauli-column
    cofactor determinant on the physical positive interval is exceptional. -/
theorem exceptional_only (t r : ℝ) (ht : 0<t) (h1 : t<1)
    (hp : val t r char=0) (hj : val t r subdet=0) :
    3*t^6+5*t^4+5*t^2-1=0 := by
  have ep := (certified t r _ _ from_true_rows.1).symm.trans hp
  have ej := (certified t r _ _ from_true_rows.2).symm.trans hj
  change rootP (t^2) r = 0 at ep
  change (-(16:ℝ))*t^7*jet (t^2) r = 0 at ej
  have hjet := (mul_eq_zero.mp ej).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ht.ne'))
  have obs := eliminate (t^2) r ep hjet
  have a : 0 < t^2 := by positivity
  have hdiff : t^2-1 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+t by linarith)]
  have left : 27*((t^2)-1)^18*(t^2)^20 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hdiff)) (pow_ne_zero _ a.ne')
  have c : 0 < (t^2)^3+4*(t^2)^2+9*(t^2)+2 := by positivity
  have d : 0 < 49*(t^2)^5+100*(t^2)^4+78*(t^2)^3+4*(t^2)^2+9*(t^2)+16 := by positivity
  unfold obstruction at obs
  have h := (mul_eq_zero.mp ((mul_eq_zero.mp obs).resolve_right d.ne')).resolve_right (pow_ne_zero 4 c.ne')
  have k := (mul_eq_zero.mp h).resolve_left left
  linear_combination k

#print axioms from_true_rows
#print axioms exceptional_only
end PrincipalXYGraph144
