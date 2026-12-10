import PortInverse134
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Data.Matrix.Basic

namespace PlaneShell135
open PortInverse134
variable {R P E : Type*} [CommRing R] [AddCommMonoid P]

private theorem merge (ε a b c d w : R) (h : ε^2=0) :
    a+ε*b+ε*w*(c+ε*d)=a+ε*(w*c+b) := by
  calc
    _ = a+ε*(w*c+b) + (w*d)*ε^2 := by ring
    _ = _ := by rw [h]; ring

/-- The first-order part of the actual port transfer, for an arbitrary edge list. -/
theorem layer_first (ε : R) (h : ε^2=0) (ends : E → P) (w : E → R)
    (es : List E) (f : P → R) (s : P) :
    layer ends (fun e => ε*w e) es f s =
    f s + ε*(es.map (fun e => w e * f (s+ends e))).sum := by
  induction es generalizing s with
  | nil => simp [layer]
  | cons e es ih =>
    simp only [layer, bond, ih, List.map_cons, List.sum_cons]
    exact merge _ _ _ _ _ _ h

theorem gap_first (ε : R) (h : ε^2=0) (n : ℕ) : (1-ε)^n=1-(n:R)*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      _ = 1-((n:R)+1)*ε + (n:R)*ε^2 := by ring
      _ = _ := by rw [h]; ring

theorem transfer_first (ε : R) (h : ε^2=0) (ends : E → P) (w : E → R)
    (es : List E) (f : P → R) (s : P) (r : ℕ) :
    (1-ε)^r * layer ends (fun e => ε*w e) es f s =
    f s+ε*((es.map (fun e => w e*f (s+ends e))).sum-(r:R)*f s) := by
  rw [gap_first ε h, layer_first ε h]
  set b := (es.map (fun e => w e*f (s+ends e))).sum
  calc
    _ = f s+ε*(b-(r:R)*f s)-(r:R)*b*ε^2 := by ring
    _ = _ := by rw [h]; ring

/-- Dividing the planar longitudinal discriminant by the square of delta is exact. -/
theorem planar_discriminant (δ h v : R) :
    let b := (2-δ)*h^2-h*v
    (2-δ+δ^2*b)^2-4*(1-δ)*(1-δ^2*h^2)^2 =
    δ^2*(1+2*(2-δ)*b+δ^2*b^2+8*(1-δ)*h^2-4*(1-δ)*δ^2*h^4) := by
  dsimp
  ring

theorem planar_radical (h u v : R) (huv : u*v=1) :
    1+4*(2*h^2-h*(u+v))+8*h^2 = (1-4*h*u)*(1-4*h*v) := by
  calc
    _ = 1-4*h*(u+v)+16*h^2*(u*v) := by rw [huv]; ring
    _ = _ := by ring

theorem seventh_sum :
    2*((17424:ℚ)+40132319933/648+6180069108193/1944+17967395003173/972)
      = 86903888779/2 := by norm_num

def bracket {A : Type*} [Ring A] (x y : A) := x*y-y*x

/-- Numerators (denominator 24) in the logarithm of the symmetric transfer. -/
theorem cubic_log {A : Type*} [Ring A] (a b : A) :
    4 • a^3+4 • b^3+3 • (a^2*b)+6 • (a*b*a)+3 • (b*a^2)+6 • (a*b^2)+6 • (b^2*a)
    -4 • (a+b)^3 = bracket a (bracket a b) - 2*bracket (a+b) (bracket a b) := by
  simp only [bracket, two_mul, pow_succ, pow_zero, one_mul, sub_eq_add_neg, add_mul,
    mul_add, mul_neg, neg_mul, mul_assoc, nsmul_add]
  abel

theorem cubic_expectation {A W : Type*} [Ring A] [AddCommGroup W] (a b : A) (mean : A →+ W)
    (stationary : mean (bracket (a+b) (bracket a b)) = 0) :
    mean (bracket a (bracket a b) - 2*bracket (a+b) (bracket a b)) =
    mean (bracket a (bracket a b)) := by
  rw [two_mul, map_sub, map_add, stationary, add_zero, sub_zero]

theorem double_gap {I : Type*} [Fintype I] [DecidableEq I] (r : I → R)
    (b : Matrix I I R) (i j : I) :
    bracket (Matrix.diagonal r) (bracket (Matrix.diagonal r) b) i j =
    (r i-r j)^2*b i j := by
  simp only [bracket, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem seventh_feedback_sum :
    2*((327024:ℚ)+9000785164145/7776+173023746883613/2916+8045921552570273/23328)
      = 262697819776319/324 := by norm_num

#print axioms transfer_first
#print axioms planar_discriminant
#print axioms planar_radical
#print axioms seventh_sum
#print axioms cubic_log
#print axioms cubic_expectation
#print axioms double_gap
#print axioms seventh_feedback_sum
end PlaneShell135
