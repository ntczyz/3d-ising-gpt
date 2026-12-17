import Energy225
set_option autoImplicit false
namespace Certificate225
open Finset

theorem orderedRoot (M m A H y : ℝ) (h : 2*(M^2-m^2)^3≤243*H)
    (a : 0≤A ∧ A≤M) (b : 0≤y) (v : 243*H≤2*y^3) : A^2-y≤m^2 := by
  by_contra l
  have t : y<M^2-m^2 := by
    linarith only [pow_le_pow_left a.1 a.2 2,lt_of_not_ge l]
  linarith only [h,v,pow_lt_pow_left t b (show (3:ℕ)≠0 by decide)]

theorem correctedZero (a : ℝ) (h : 0≤a) : corrected a (1-a^2)=1 := by
  have p : 0<1+a := by linarith
  unfold corrected lower radius
  field_simp [p.ne']
  ring

theorem twoWay (s t p q e w : ℝ) (h : t≤p) (d : 0≤s-q ∧ s-q≤t)
    (a : 0≤s-e ∧ s-e≤w) : e-p≤q ∧ q≤e+w := by constructor <;> linarith

theorem sixnorm (a b : ℝ) (h : 0≤a) (p : 0≤b) : (a+b)^6≤32*(a^6+b^6) := by
  have g : 0≤(a-b)^2*(31*a^4+56*a^3*b+66*a^2*b^2+56*a*b^3+31*b^4) := by
    positivity
  linarith only [g]

theorem totalSix {I : Type*} (s : Finset I) (w f g : I→ℝ) (e z h : ℝ)
    (p : ∀i∈s, 0≤w i) (b : 0≤e) (u : ∀i∈s, 0≤f i)
    (a : ∀i∈s, |g i|≤f i+e) (m : ∑i∈s,w i≤z)
    (l : ∑i∈s, w i*(f i)^6 ≤ 81*h/2) :
    ∑i∈s, w i*(g i)^6≤32*(81*h/2+z*e^6) := by
  have c : (∑i∈s, w i*(g i)^6) ≤ ∑i∈s,32*(w i*(f i)^6+w i*e^6) := by
    apply sum_le_sum
    intro i k
    have t := (pow_le_pow_left (abs_nonneg _) (a i k) 6).trans (sixnorm _ _ (u i k) b)
    rw [show |g i|^6=(g i)^6 by
      rw [show (6:ℕ)=2*3 by decide,pow_mul,sq_abs,pow_mul]] at t
    linarith only [mul_le_mul_of_nonneg_left t (p i k)]
  rw [←mul_sum,sum_add_distrib,←sum_mul] at c
  linarith only [c,l,mul_le_mul_of_nonneg_right m (pow_nonneg b 6)]

#print axioms orderedRoot
#print axioms correctedZero
#print axioms twoWay
#print axioms sixnorm
#print axioms totalSix
end Certificate225
