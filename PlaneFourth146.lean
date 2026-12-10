import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PlaneFourth146

/-- Coincident-pair and common-one-edge exclusions per original site. -/
theorem repeated_pairs (p q : ℝ) :
    -(p^2-q)/2-q/4 = -p^2/2+q/4 := by ring

theorem four_distinct (h a b c : ℝ) :
    (h^2-a^2-b^2-c^2)+(a^2+b^2+c^2)=h^2 := by ring

/-- Lebowitz and GKS suffice; only crossed products of pairings occur on the right. -/
theorem same_bound (h a b c : ℝ) (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (A : a≤h) (B : b≤h) (C : c≤h) (H : h≤a+b+c) :
    |h^2-a^2-b^2-c^2| ≤ 2*(a*b+a*c+b*c) := by
  have h0 : 0≤h := a0.trans A
  have lo (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
      (X : x≤h) (Y : y≤x) (Z : z≤x) :
      -2*(x*y+x*z+y*z) ≤ h^2-x^2-y^2-z^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr X) (add_nonneg h0 hx),
       mul_nonneg (sub_nonneg.mpr Y) hy,mul_nonneg (sub_nonneg.mpr Z) hz,
       mul_nonneg hx hy,mul_nonneg hx hz,mul_nonneg hy hz]
  apply abs_le.mpr
  constructor
  · rcases le_total a b with ab|ba
    · rcases le_total b c with bc|cb
      · linarith only [lo c a b c0 a0 b0 C (ab.trans bc) bc]
      · linarith only [lo b a c b0 a0 c0 B ab cb]
    · rcases le_total a c with ac|ca
      · linarith only [lo c a b c0 a0 b0 C ac (ba.trans ac)]
      · linarith only [lo a b c a0 b0 c0 A ba ca]
  · nlinarith [mul_nonneg (sub_nonneg.mpr H) (show 0≤a+b+c+h by linarith)]

theorem adjacent_bound (h a b c : ℝ) (a0 : 0≤a) (A : a≤h) (H : h≤a+b+c) :
    0≤a*(h-a) ∧ a*(h-a)≤a*(b+c) := by
  exact ⟨mul_nonneg a0 (sub_nonneg.mpr A),mul_le_mul_of_nonneg_left (by linarith) a0⟩

theorem pf_error (p d a b c : ℝ) :
    (p+d)^2-p^2=2*p*d+d^2 ∧
    2*(a+b+c)*(p+d)-2*(a+b+c)*p=2*(a+b+c)*d := by constructor <;> ring

theorem isolated_sixth : 2*(1/8:ℚ)=1/4 ∧ 2*(1/4:ℚ)=1/2 := by norm_num

def num₁ (u : ℝ) := 8*u^3*(1+u+u^2)^2
def den₁ (u : ℝ) := (1-u)^7
def num₂ (u : ℝ) := 16*u^3*(u^6+4*u^5+6*u^4+9*u^3+6*u^2+4*u+1)
def den₂ (u : ℝ) := (1-u)^7*(1+u+u^2)

/-- Clear the rational sum consisting of the same-interface and adjacent-interface
collinear errors. G(u,1,u) and G(u,u,u) have been substituted. -/
theorem two_errors (u : ℝ) :
    16*u^3*(1+u+u^2)^2*(1+u+u^2)+
      16*u^4*(1+u^2)^2 = num₂ u := by unfold num₂; ring

theorem same_principal (z : ℝ) :
    32*num₁ (z-1)-(-2+3*z-3*z^2)*den₁ (z-1) =
     z^3*(-3*z^6+45*z^5-40*z^4-160*z^3+384*z^2-352*z+128) := by
  unfold num₁ den₁
  ring

theorem combined_principal (z : ℝ) :
    16*num₂ (z-1)-(6-9*z-7*z^2)*den₂ (z-1) =
     z^3*(-7*z^8+96*z^7-296*z^6+385*z^5+88*z^4-1280*z^3+2272*z^2-1888*z+640) := by
  unfold num₂ den₂
  ring

theorem nonzero_pole_denominators : den₁ (-1)=128 ∧ den₂ (-1)=128 := by
  norm_num [den₁,den₂]

#print axioms repeated_pairs
#print axioms four_distinct
#print axioms same_bound
#print axioms adjacent_bound
#print axioms pf_error
#print axioms isolated_sixth
#print axioms two_errors
#print axioms same_principal
#print axioms combined_principal
#print axioms nonzero_pole_denominators
end PlaneFourth146
