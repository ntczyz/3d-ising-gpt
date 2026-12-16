import Tower211
import Cartier210

namespace Plane212
open PowerSeries Ghost211

theorem shifted_power {R : Type} [CommRing R] {x y d : R}
    (h : x=y+2*d) (k m : ℕ) :
    (2:R)^(k+1) ∣ x^(2^k*m)-y^(2^k*m) := by
  obtain ⟨z,hz⟩ := Contact210.fresh h k
  rw [pow_mul x,pow_mul y]
  apply dvd_trans (show (2:R)^(k+1) ∣ x^(2^k)-y^(2^k) from
    ⟨z,by rw [hz];ring⟩)
  exact sub_dvd_pow_sub_pow _ _ m

theorem theta_Xsq : theta (X^2) = 2*X^2 := by
  rw [sq,theta_mul,show theta X=X by simp [theta]]
  ring

theorem corrected (P A B D : PowerSeries ℤ)
    (h : P*(1-X^2)=A*(1+X^2))
    (hb : theta A=B*A) (hd : D*(1-X^4)=4*X^2) :
    theta P=(B+D)*P := by
  have hc := congrArg theta h
  have hs : theta (1-X^2)= -2*X^2 := by
    rw [show theta (1-X^2)=theta 1-theta (X^2) by simp only [theta,map_sub,mul_sub],
        theta_one,theta_Xsq]
    ring
  rw [theta_mul,theta_mul,hs,theta_add,theta_one,theta_Xsq,hb] at hc
  have hn : (1-X^4 : PowerSeries ℤ)≠0 := by
    intro e
    have := congrArg (constantCoeff ℤ) e
    simp at this
  apply mul_left_cancel₀ hn
  linear_combination (1+(X : PowerSeries ℤ)^2)*hc - (2*(X : PowerSeries ℤ)^2+B*(1+(X : PowerSeries ℤ)^2))*h - P*hd

theorem final_transfer (G P A B b D U : PowerSeries ℤ)
    (hp : P*(1-X^2)=A*(1+X^2))
    (hb : theta A=B*A) (hd : D*(1-X^4)=4*X^2)
    (hg : theta G=b*G) (h : G=P*(1+C ℤ 4*U)) (hn : P≠0) (a m : ℕ) :
    (2:ℤ)^(a+2) ∣ coeff ℤ (2^a*m) b -
      (coeff ℤ (2^a*m) B + coeff ℤ (2^a*m) D) := by
  rw [← map_add,pow_succ _ (a+1)]
  exact transfer a m G P b (B+D) U 2 h hg (corrected P A B D hp hb hd) hn

#print axioms shifted_power
#print axioms theta_Xsq
#print axioms corrected
#print axioms final_transfer
end Plane212
