import Modes171Strip
noncomputable section
namespace Strip171

def h (y : ℝ) := 1+6*y^2+y^4
def b0 (y : ℝ) := (1-y^2)^2
def l (y : ℝ) := (h y)^2+(b0 y)^2
def b (y : ℝ) := (h y)*(b0 y)+(b0 y)^2
def d (y : ℝ) := 2*(b0 y)^2
def mode (y : ℝ) (i k : ℕ) :=
  cross (power (l y) (b y) (d y) i) (power (l y) (b y) (d y) k)

theorem square_entries (y : ℝ) :
    ((1+y)^4+(1-y)^4)/2=h y ∧ (1+y)^2*(1-y)^2=b0 y ∧
    ((1+y)^4-(1-y)^4)/2=4*y*(1+y^2) := by
  unfold h b0
  constructor
  · ring
  constructor <;> ring

theorem physical_gap (y : ℝ) (p : 0<y) (q : y≠1) (r k : ℕ) :
    mode y (r+1+k) (k+1)<mode y (r+1+k+1) k := by
  have e : 0 < b0 y := by
    have a : 1-y^2≠0 := by
      rw [show 1-y^2=(1-y)*(1+y) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm q)) (by positivity)
    exact sq_pos_of_ne_zero a
  have j : h y-b0 y=8*y^2 := by unfold h b0;ring
  have g : b0 y<h y := sub_pos.mp (by rw [j]; positivity)
  have u := lt_trans e g
  apply strict
  · unfold l d
    nlinarith [mul_pos (sub_pos.mpr g) (add_pos u e)]
  · unfold b
    positivity
  · unfold d
    positivity
  · have t : l y*d y - b y^2=b0 y^2*(h y-b0 y)^2 := by unfold l b d; ring
    rw [←sub_pos,t,j]
    positivity

-- Two polynomials of the 4 by 4 neutral block; x = exp(-4K).
def sixth (x : ℝ) := 1-4*x^2+6*x^4-4*x^6+x^8
def seventh (x : ℝ) := 1-6*x^2+8*x^3-8*x^5+6*x^6-x^8

theorem crossing (x : ℝ) (p : 0<x) (q : x<1) :
    sixth x = seventh x ↔ x^2+2*x=1 := by
  have d : sixth x-seventh x=(2*x^2*(x-1)^3*(x+1))*(x^2+2*x-1) := by
    unfold sixth seventh;ring
  have nz : 2*x^2*(x-1)^3*(x+1)≠0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr q.ne))) (by positivity)
  rw [←sub_eq_zero,d,mul_eq_zero,or_iff_right nz,sub_eq_zero]

#print axioms square_entries
#print axioms physical_gap
#print axioms crossing
end Strip171
