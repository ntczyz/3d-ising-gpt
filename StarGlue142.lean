import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

namespace StarGlue142

section
variable {F : Type*} [CommRing F]
abbrev V (F : Type*) := F × F
def addV (p q : V F) : V F := (p.1+q.1,p.2+q.2)
def mulV (a : F) (p : V F) : V F := (a*p.1,a*p.2)
def seed (r : F) : V F := (1,r-1)
def den (u r : F) : F := (r-u)*(u-1)^2*(2*r-u-1)

/-- u times the true two-component block in the conjugated central-edge basis.
    The bare eigenvalue r obeys (r-1)(r-u)=uc². -/
def block (u r A B : F) (v : V F) : V F :=
  (A*u*(v.1+v.2),B*((r-1)*(r-u)*v.1+u*v.2))
def proj (u r : F) (v : V F) : F := (r-u)*v.1+v.2

/-- The following eigenvector/eigenvalue coefficient numerators all have the
    *same* denominator den(u,r). This keeps the certificates polynomial. -/
def w10 (u r : F) : V F :=
  (-u*(2*r-u-1)^2*(u-1), -(r-1)*(u+1)*(r-u)*(u-1)*(2*r-u-1))
def w11 (u r : F) : V F :=
  (u^2*(4*r-u-3)*(2*r-u-1),
   (r-1)*(r*u^2+2*r*u+r-u^3-3*u^2)*(2*r-u-1))
def w20 (u r : F) : V F := (0,-r*(r-1)*(r-u-1)*(u-1)^2)
def k20 (u r : F) : F := -r*(3*r*u+r-u^2-2*u-1)*(r-u)*(u-1)
def w21 (u r : F) : V F :=
  (u*(r-1)*(u+1)^2, (r-1)*(u+1)*(r*u-r+u+1)*(r-u))

def numerator (u d : F) : F :=
  (1-u)^2*(1+5*u+u^2)+2*d*(1-u)*(1+8*u+u^2)+d^2*(1+14*u+u^2)
def responseN (u r : F) : F := (r-1)*(1+u)*numerator u (r-1)

set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false

theorem seed_eq (u r : F) :
    block u r 1 u (seed r) = mulV (u*r) (seed r) := by
  apply Prod.ext <;> dsimp [block,seed,mulV] <;> ring

theorem dual_eq (u r x y : F) :
    proj u r (block u r 1 u (x,y)) = u*r*proj u r (x,y) := by
  dsimp [proj,block]; ring

theorem degree10 (u r : F) :
    mulV (u*r) (w10 u r) = block u r u u (addV (w10 u r) (mulV (den u r) (seed r))) := by
  apply Prod.ext <;> dsimp [mulV,w10,block,addV,seed,den] <;> ring

theorem degree11 (u r : F) :
    mulV (u*r) (w11 u r) = block u r (u^2) u
       (addV (w11 u r) (addV (mulV 2 (w10 u r)) (mulV (den u r) (seed r)))) := by
  apply Prod.ext <;> dsimp [mulV,w10,w11,block,addV,seed,den] <;> ring

theorem degree20 (u r : F) :
    addV (mulV (u*r) (w20 u r)) (mulV (u*k20 u r) (seed r)) =
    block u r 1 u (addV (w20 u r) (w10 u r)) := by
  apply Prod.ext <;> dsimp [mulV,w10,w20,k20,block,addV,seed] <;> ring

theorem degree21 (u r : F) :
    addV (mulV (u*r*den u r) (w21 u r)) (mulV (u*k20 u r) (w10 u r)) =
    mulV (den u r) (block u r u u (addV (w21 u r) (addV (w11 u r) (addV (w20 u r) (w10 u r))))) := by
  apply Prod.ext <;> dsimp [mulV,w10,w11,w20,w21,k20,block,addV,den] <;> ring

/-- At bidegree (2,2) the logarithm is lambda22/r-(lambda20/r)^2.
    Project the eigenvector equation with the exact left eigenvector. The
    response has denominator (r-u)(u-1)^2(2r-u-1)^3. -/
theorem mixed_log (u r : F) :
    r*(den u r * proj u r (block u r 1 u (addV (mulV 2 (w21 u r)) (w11 u r)))
       - 2*u*k20 u r * proj u r (w20 u r)) - u*(2*r-u-1)*(k20 u r)^2 =
      responseN u r * r^2*(r-u)*(u-1)^2*u := by
  dsimp [proj,addV,block,mulV,w11,w20,w21,k20,den,responseN,numerator]
  ring

/-- Coefficient at the first shared-bond return after clearing (1-u)^7.
    The first coefficient of r-1 in c² is u/(1-u). -/
theorem first_bridge (u : F) :
    u*(1+u)*numerator u 0 = (1-u)^2 * (u*(1+u)*(1+5*u+u^2)) := by
  dsimp [numerator]; ring

theorem narayana_elimination (A R H W z : F)
    (one : H-A=z*H*W) (two : 2*W=z*(H^2+W^2-R^2)) :
    z^2*H^4 - (1+R^2*z^2)*H^2 + A^2 = 0 := by
  have aux : z^2*H^2*(H^2-R^2)=H^2-A^2 := by
    calc
      _ = z*H^2*(2*W-z*W^2) := by rw [two]; ring
      _ = 2*H*(z*H*W)-(z*H*W)^2 := by ring
      _ = _ := by rw [← one]; ring
  linear_combination aux

theorem response_squares (u d : F) :
    numerator u d = (1+u)^2*(1-u+d)^2 + 3*u*(1-u+2*d)^2 := by
  dsimp [numerator]; ring

/-- g is the numerator after suppressing the common explicit weight
    (-1)^(k-1) u^k (1+u) / (2(k+1)(1-u)^(2k+3)). -/
def weight (u : F) (k : ℕ) : F := ((k : F)+1)*(1+u)^2+6*u
def g (u : F) (k : ℕ) : F := (k : F)*(Nat.centralBinom k : F)*weight u k

theorem all_orders_step (u : F) (k : ℕ) :
    (k : F)*weight u k*g u (k+1) = 2*(2*(k : F)+1)*weight u (k+1)*g u k := by
  have hk := congrArg (fun n : ℕ => (n : F)) (Nat.succ_mul_centralBinom_succ k)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hk
  dsimp [g]
  simp only [Nat.cast_add,Nat.cast_one]
  linear_combination (k : F)*weight u k*weight u (k+1)*hk

end

theorem positive (u d : ℝ) (hp : 0<u) (hl : u<1) (hd : 0<d) :
    0 < d*(1+u)*numerator u d := by
  have h : 0 < 1-u := sub_pos.mpr hl
  unfold numerator
  positivity

#print axioms seed_eq
#print axioms dual_eq
#print axioms degree10
#print axioms degree11
#print axioms degree20
#print axioms degree21
#print axioms mixed_log
#print axioms first_bridge
#print axioms narayana_elimination
#print axioms response_squares
#print axioms all_orders_step
#print axioms positive
end StarGlue142
