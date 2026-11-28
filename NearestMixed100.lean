import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace NearestMixed100
noncomputable section
variable {F : Type*} [NontriviallyNormedField F]
def pressure (r : F) := (1+13*r+13*r^2+r^3)/(1-r)^3
def response (x : F) := 8*x*(4+13*x^2+4*x^4)/(1-x^2)^3
theorem pressure_derivative (r : F) (h : 1-r≠0) :
 HasDerivAt pressure (4*(4+13*r+4*r^2)/(1-r)^4) r := by
 have a:=hasDerivAt_id r
 have p:=(((hasDerivAt_const r (1:F)).add (a.const_mul 13)).add ((a.pow 2).const_mul 13)).add (a.pow 3)
 have q:=((hasDerivAt_const r (1:F)).sub a).pow 3
 convert p.div q (pow_ne_zero 3 h) using 1
 dsimp
 field_simp
 ring
-- K may be any real or complex parameter with x'=1−x².
theorem physical_response (x : F → F) (k : F) (hx : HasDerivAt x (1-(x k)^2) k)
    (hn : 1-(x k)^2≠0) :
 HasDerivAt (fun l => pressure ((x l)^2)) (response (x k)) k := by
 have d:=(pressure_derivative ((x k)^2) hn).comp k (hx.pow 2)
 convert d using 1
 unfold response
 field_simp
 ring
def spinVar (k : ℝ) := (Real.exp (2*k)-1)/(Real.exp (2*k)+1)
theorem spin_derivative (k : ℝ) : HasDerivAt spinVar (1-spinVar k^2) k := by
 have he:=(Real.hasDerivAt_exp (2*k)).comp k ((hasDerivAt_id k).const_mul 2)
 have nz : Real.exp (2*k)+1≠0 := by positivity
 have num:=he.sub_const 1
 have den:=he.add_const 1
 convert num.div den nz using 1
 unfold spinVar
 dsimp
 field_simp
 ring
theorem real_temperature (k : ℝ) : HasDerivAt (fun l => pressure ((spinVar l)^2)) (response (spinVar k)) k := by
 apply physical_response _ _ (spin_derivative _)
 unfold spinVar
 have nz : Real.exp (2*k)+1≠0 := by positivity
 intro h
 field_simp [nz] at h
 nlinarith [Real.exp_pos (2*k)]
-- The diagonal family has all coefficients 32+84n(n+1), with total power u^(2n+5).
def coeff (n : ℕ) : ℤ := 32+84*(n:ℤ)*(n+1)
theorem numerator_coeff : coeff 0=32 ∧ coeff 1-3*coeff 0=104 ∧
 coeff 2-3*coeff 1+3*coeff 0=32 := by decide
theorem series_coeff (n : ℕ) :
 coeff (n+3)-3*coeff (n+2)+3*coeff (n+1)-coeff n=0 := by
 unfold coeff
 push_cast
 ring
-- Independent cubic-lattice pencil check: real nearest-neighbor walks through order five.
abbrev Pt := Int × Int × Int
def moves : List Pt := [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def auditPaths : Nat → Pt → List Pt → Nat → Nat → Nat × Nat
 | 0,p,_,y,z => if p=(1,0,0) then (1,if y=2 ∧ z=2 then 1 else 0) else (0,0)
 | k+1,p,seen,y,z => (moves.map fun e =>
    let q:Pt:=(p.1+e.1,p.2.1+e.2.1,p.2.2+e.2.2)
    if seen.contains q then (0,0) else auditPaths k q (q::seen)
      (y+(if e.2.1=0 then 0 else 1)) (z+(if e.2.2=0 then 0 else 1))).foldl
       (fun a b => (a.1+b.1,a.2+b.2)) (0,0)
def exactWalks (n : Nat) := auditPaths n (0,0,0) [(0,0,0)] 0 0
theorem isotropic_counts : exactWalks 1=(1,0) ∧ exactWalks 3=(4,0) ∧ exactWalks 5=(44,32) := by native_decide
theorem fifth : (exactWalks 5).1-(exactWalks 3).1=40 := by native_decide
end
end NearestMixed100


