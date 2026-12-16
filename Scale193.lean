import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Assembly of the per-site eighth coefficient in the squared anisotropic
variables. The combinatorial inputs are exposed here, not assumed as axioms. -/
namespace Scale193
noncomputable section
def p2 (a b c : ℂ) := a^2+b^2+c^2
def p3 (a b c : ℂ) := a^3+b^3+c^3
def p4 (a b c : ℂ) := a^4+b^4+c^4
def m31 (a b c : ℂ) := a^3*(b+c)+b^3*(a+c)+c^3*(a+b)
def m22 (a b c : ℂ) := a^2*b^2+b^2*c^2+c^2*a^2
def m211 (a b c : ℂ) := a*b*c*(a+b+c)
def B6 (r a b c : ℂ) :=
  -(r-1)*p3 a b c+a^2*(b+c)+b^2*(a+c)+c^2*(a+b)-36*a*b*c
def B8 (r a b c : ℂ) :=
  (43/8-2*r)*p4 a b c+(8-12*r)*m31 a b c+37/2*m22 a b c-222*m211 a b c

def fromCounts (r P Q R S : ℂ) :=
  (Q+5/2*R+58*S) + (-316*S) +
  (-18*Q-18*R-64*S) + (-8*S) + (-12*(r-2)*Q) +
  (32*R+128*S) + (-20*S) + (-2*P+Q+2*R) +
  (-2*(r-3)*P) + (5/4*P+1/8*P)

theorem assembly (r a b c : ℂ) :
    fromCounts r (p4 a b c) (m31 a b c) (m22 a b c) (m211 a b c) = B8 r a b c := by
  unfold fromCounts B8
  ring

theorem uniform (r : ℂ) :
    B6 r 1 1 1= -27-3*r ∧ B8 r 1 1 1= -4371/8-78*r := by
  unfold B8 B6 p4 p3 m31 m22 m211
  constructor <;> ring

theorem special (r a : ℂ) :
    B6 r a (-a) 0=0 ∧ B8 r a (-a) 0=(53/4+20*r)*a^4 := by
  unfold B8 B6 p4 p3 m31 m22 m211
  constructor <;> ring

theorem differences (r a b c : ℂ) :
    B6 (r+1) a b c - B6 r a b c = -p3 a b c ∧
    B8 (r+1) a b c - B8 r a b c =
      10*p4 a b c-12*(a+b+c)*p3 a b c := by
  unfold B6 B8 p4 p3 m31 m22 m211
  constructor <;> ring

theorem symmetric (r a b c : ℂ) :
    B6 r a b c = -(r-1)*p3 a b c+(a+b+c)*(a*b+a*c+b*c)-39*a*b*c ∧
    p3 a b c = (a+b+c)^3-3*(a+b+c)*(a*b+a*c+b*c)+3*a*b*c ∧
    p4 a b c = (a+b+c)*p3 a b c-(a*b+a*c+b*c)*((a+b+c)^2-2*(a*b+a*c+b*c))+
       (a+b+c)*(a*b*c) := by
  unfold B6 p3 p4
  constructor
  · ring
  constructor <;> ring

theorem symmetric_zero (x y z : ℂ)
    (d : x*y-39*z=0) (e : x^3-3*x*y+3*z=0)
    (f : -y*(x^2-2*y)+x*z=0) : x=0 ∧ y=0 ∧ z=0 := by
  have g : x*y=13/38*x^3 := by linear_combination ( -d - 13*e)/38
  have h : z=x^3/114 := by linear_combination (-3*d-e)/114
  have k : x^6=0 := by
    have l : x^2*(-y*(x^2-2*y)+x*z)=(-13/38 + 2*(13/38)^2 + 1/114)*x^6 := by
      linear_combination (-x^3+2*(x*y+13/38*x^3))*g+x^3*h
    rw [show (-y*(x^2-2*y)+x*z)=0 from f,mul_zero] at l
    exact (mul_eq_zero.mp l.symm).resolve_left (by norm_num)
  have u := pow_eq_zero k
  rw [u] at h f
  have yy : y^2=0 := by linear_combination f/2
  exact ⟨u,pow_eq_zero yy,by simpa using h⟩

theorem cannot_cancel (r a b c : ℂ) (b0 : B6 r a b c=0)
    (b1 : B6 (r+1) a b c=0) (flat : B8 (r+1) a b c=B8 r a b c) :
    a=0 ∧ b=0 ∧ c=0 := by
  obtain ⟨t,u⟩ := differences r a b c
  rw [b0,b1,sub_self,eq_neg_iff_add_eq_zero,zero_add] at t
  rw [flat,sub_self,t,mul_zero,sub_zero] at u
  have v : p4 a b c=0 := (mul_eq_zero.mp u.symm).resolve_left (by norm_num)
  obtain ⟨f,g,h⟩ := symmetric r a b c
  rw [b0,t,mul_zero,zero_add] at f
  rw [t] at g
  rw [v,t,mul_zero,zero_sub] at h
  obtain ⟨x,y,z⟩ := symmetric_zero (a+b+c) (a*b+a*c+b*c) (a*b*c)
    (by linear_combination -f) (by linear_combination -g) (by linear_combination -h)
  have p (w : ℂ) (hw : w=a ∨ w=b ∨ w=c) : w=0 := by
    have e : (w-a)*(w-b)*(w-c)=0 := by
      rcases hw with h|h|h <;> rw [h] <;> ring
    have q : w^3=0 := by linear_combination e+w^2*x-w*y+z
    exact pow_eq_zero q
  exact ⟨p _ (Or.inl rfl),p _ (Or.inr (Or.inl rfl)),p _ (Or.inr (Or.inr rfl))⟩

-- The change from z=tanh δ to δ itself removes all pure eighth powers
-- from the change with scale, since tanh(δ)^6=δ^6-2δ^8+...
theorem physical_change (r a b c : ℂ) :
    B8 (r+1) a b c-B8 r a b c+2*p4 a b c= -12*m31 a b c := by
  rw [(differences r a b c).2]
  unfold p4 p3 m31
  ring

theorem physical (r : ℂ) :
    B8 r 1 1 1-2*B6 r 1 1 1+18/5-17/840= -102647/210-72*r := by
  rw [(uniform r).1,(uniform r).2]
  ring

#print axioms physical_change
#print axioms physical
#print axioms assembly
#print axioms uniform
#print axioms special
#print axioms differences
#print axioms symmetric
#print axioms symmetric_zero
#print axioms cannot_cancel
end
end Scale193
