import Triples209
open Finset
open scoped BigOperators
namespace Return209
variable {R I : Type} [CommRing R] [Fintype I]

theorem linear_num (h16 : (16:R)=0) (v : R) :
    (1+16*v+46*v^2+16*v^3+v^4)*(1+v)^2=
    ((1+v)^2-4*v)*(1+6*v+v^2)*(1+14*v+v^2) := by
  linear_combination (2*v^4 + 16*v^3 + 2*v^2) * h16

theorem cubic_num (h8 : (8:R)=0) (v : R) :
    -2*(1+v)^2= -2*(1+14*v+v^2) := by
  linear_combination (3*v) * h8

/-- I contains the nonzero sites required for one fixed truncation.
    P is the Green kernel seen from the six neighbors, W from 0. -/
theorem isotropic_return (P : Fin 6 → I → R) (W B : I → R)
    {α C g : R} (h : ∀ e, C-g=∑ i, (P e i - g * W i)*B i)
    (hw : ∀ i, α*(∑ e, P e i)=W i) :
    6*α*(C-g)=∑ i, (1-6*α*g)*W i*B i := by
  calc
    _ = α*(∑ _e : Fin 6, (C-g)) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ = ∑ i, α*(∑ e, (P e i-g*W i)*B i) := by
      rw [←mul_sum,sum_comm]
      exact congrArg (α * ·) (sum_congr rfl (fun e _ => h e))
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [←sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linear_combination (B i)*hw i

/-- Divide out the entire factor 2α in the source domain, never
    after passing to characteristic 16. -/
theorem divide_center [IsDomain R] {α C g p q A B T : R}
    (hn : 2*α≠0)
    (h : 6*α*(C-g)=α*p*(12*A+8*B)+6*(α*q)*T) :
    3*(C-g)=p*(6*A+4*B)+3*q*T := by
  apply mul_left_cancel₀ hn
  linear_combination h

theorem branch_cost (h16 : (16:R)=0) (b c : R) :
    (2*b)^4=0 ∧ 16*c=0 := by
  constructor
  · rw [mul_pow,show (2:R)^4=16 by ring,h16,zero_mul]
  · rw [h16,zero_mul]

/-- p=β/α, q=γ/α. The two off-axis classes need respectively
    two bits and one bit. No cancellation of a nonunit occurs. -/
theorem nearest16 (h16 : (16:R)=0) {C g p q A B T L Z a b k j : R}
    (h : 3*(C-g)=p*(6*A+4*B)+3*q*T)
    (hp : p = -2*L^2+8*k) (hq : q=16*j) (ha : A=Z+4*a) (hb : B=2*b) :
    C=g-4*L^2*Z := by
  rw [hp,hq,ha,hb] at h
  have e : 3*(C-g+4*L^2*Z)=0 := by
    linear_combination h + (-3*L^2*a-L^2*b+3*k*Z+12*k*a+4*k*b+3*j*T)*h16
  linear_combination 11*e + (-2*(C-g+4*L^2*Z))*h16

theorem reciprocal32 (h32 : (32:R)=0) (M T : R) :
    (1+4*M+16*T)*(1-4*M+16*(M^2-T))=1 := by
  linear_combination (2*M^3 + 8*M^2*T - 4*M*T - 8*T^2) * h32

#print axioms linear_num
#print axioms cubic_num
#print axioms isotropic_return
#print axioms divide_center
#print axioms branch_cost
#print axioms nearest16
#print axioms reciprocal32
end Return209
