import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RGTree27
open scoped BigOperators

-- Finite local-moment extraction: test against degree <= 2 polynomials.
theorem localMoments {ι : Type*} [Fintype ι] (w x : ι → ℝ) (A B C : ℝ) :
    (∑ i, w i*(A+B*x i+C*(x i)^2)) =
    ((∑ i, w i*(x i)^2)-(∑ i, w i*x i))/2*(A-B+C)+
    ((∑ i, w i)-(∑ i, w i*(x i)^2))*A+
    ((∑ i, w i*(x i)^2)+(∑ i, w i*x i))/2*(A+B+C) := by
  calc
    _ = ∑ i, (A*w i+B*(w i*x i)+C*(w i*(x i)^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum]; ring

-- A discrete homological equation: exact if the retained subsystem is linear.
theorem nonresonant (α β τ c x y g err : ℝ) (p q : Nat)
    (h : τ-α^p*β^q ≠ 0) :
    τ*g+c*x^p*y^q+err+(c/(τ-α^p*β^q))*(α*x)^p*(β*y)^q =
    τ*(g+(c/(τ-α^p*β^q))*x^p*y^q)+err := by
  rw [mul_pow,mul_pow]
  field_simp
  ring

theorem resonance (α β τ c b x y g : ℝ) (p q : Nat)
    (h : τ=α^p*β^q) :
    τ*g+c*x^p*y^q+b*(α*x)^p*(β*y)^q-τ*(g+b*x^p*y^q)=c*x^p*y^q := by
  rw [h,mul_pow,mul_pow]
  ring

def diag (a : ℝ) := a+2*a^2
def step (a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1+a*x.2,3*a^2*x.1+diag a*x.2)
def amplitude (r : ℝ) (x : ℝ × ℝ) := x.2-r*x.1

theorem combCoordinate (a r : ℝ) (x : ℝ × ℝ)
    (fix : 3*a^2+diag a*r-r-a*r^2=0) :
    amplitude r (step a x)=(diag a-a*r)*amplitude r x := by
  simp [amplitude,step]
  nlinarith only [congrArg (fun q : ℝ => q*x.1) fix]

def iterate (a : ℝ) (x : ℝ × ℝ) : Nat → ℝ × ℝ
  | 0 => x
  | n+1 => step a (iterate a x n)

theorem combAllOrders (a r : ℝ) (x : ℝ × ℝ) (n : Nat)
    (fix : 3*a^2+diag a*r-r-a*r^2=0) :
    amplitude r (iterate a x n)=(diag a-a*r)^n*amplitude r x := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [iterate,combCoordinate _ _ _ fix,ih,pow_succ]; ring

-- The vacuum scale is retained, including its exact endpoint factor.
theorem pressureTelescopes (a r : ℝ) (n : Nat)
    (fix : 3*a^2+diag a*r-r-a*r^2=0) (x : ℝ × ℝ) :
    let f:=iterate a x n
    f.2-r*f.1=(diag a-a*r)^n*(x.2-r*x.1) :=
  combAllOrders _ _ _ _ fix

theorem crossRatio (a r s : ℝ) (x : ℝ × ℝ) (n : Nat)
    (hr : 3*a^2+diag a*r-r-a*r^2=0)
    (hs : 3*a^2+diag a*s-s-a*s^2=0)
    (hn : diag a-a*s≠0) (hx : amplitude s x≠0) :
    amplitude r (iterate a x n)/amplitude s (iterate a x n)=
    ((diag a-a*r)/(diag a-a*s))^n*(amplitude r x/amplitude s x) := by
  rw [combAllOrders _ _ _ _ hr,combAllOrders _ _ _ _ hs,div_pow]
  field_simp
end RGTree27
namespace RGTree27
-- When the lower mode is nonlinear the reintroduced term must be kept.
theorem leakage (α τ c x g u err : ℝ) (hn : τ-α^2≠0) :
    τ*g+c*x^2+err+c/(τ-α^2)*(α*x+u)^2-τ*(g+c/(τ-α^2)*x^2) =
    err+c/(τ-α^2)*u*(2*α*x+u) := by
  field_simp
  ring

theorem removable (α β τ k x y g err : ℝ) (p q : Nat) :
    τ*g+((τ-α^p*β^q)*k)*x^p*y^q+err+k*(α*x)^p*(β*y)^q =
    τ*(g+k*x^p*y^q)+err := by
  rw [mul_pow,mul_pow]
  ring
end RGTree27
namespace RGTree27
-- Connected subtraction on a genuine elementary cubic face; X,Y opposite bonds.
def squareRows (source : Nat) : List Nat := Id.run do
  let mut states:=#[(0,0)]
  for edge in [3,6,12,9] do
    let old:=states
    for (mask,k) in old do states:=states.push (mask ^^^ edge,k+1)
  return (List.range 5).map (fun k => (states.toList.filter (fun p => p==(source,k))).length)
theorem faceSources :
    squareRows 0=[1,0,0,0,1] ∧ squareRows 3=[0,1,0,1,0] ∧
    squareRows 12=[0,1,0,1,0] ∧ squareRows 15=[0,0,2,0,0] := by native_decide
theorem faceConnected (t : ℝ) :
    2*t^2*(1+t^4)-(t+t^3)^2=t^2*(1-t^2)^2 := by ring
end RGTree27
