import Axis192
import Mathlib.Tactic.FieldSimp

/-! Exact local centering and the two different ways squares can meet.
All moments below are unstandardized. No positivity limit is assumed. -/
namespace Cavity192
noncomputable section

def mass (u v : ℝ) := 1+v*u^2
def edge (u v : ℝ) := 1+v*u
def shift (u v x : ℝ) := mass u v*x-u*edge u v
def prob (u v : ℝ) := u*edge u v/mass u v
def coeff (u v : ℝ) := v*(mass u v)^2/(edge u v)^2
def moment (p : ℝ) (n : ℕ) := (1-p)*(-p)^n + p*(1-p)^n
def s (p : ℝ) := p*(1-p)
def joined (p c : ℝ) (m : ℕ) := (c*s p)^m*c*(1-2*p)^2

theorem binary (u v x y : ℝ) (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    mass u v*(edge u v)^2*(1+v*x*y) =
    (1+v*u*x)*(1+v*u*y)*((edge u v)^2+v*shift u v x*shift u v y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp only [mass,edge,shift] <;> ring

theorem centered (u v x y : ℝ) (h : mass u v ≠ 0) (g : edge u v ≠ 0)
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    1+v*x*y = ((1+v*u*x)*(1+v*u*y)/mass u v)*
      (1+coeff u v*(x-prob u v)*(y-prob u v)) := by
  have hh := binary u v x y hx hy
  unfold coeff prob
  field_simp
  unfold shift at hh
  linear_combination (mass u v)^2*hh

theorem cancel (u v : ℝ) (h : mass u v ≠ 0) (g : edge u v ≠ 0) :
    coeff u v * s (prob u v)=v*u*(1-u)/edge u v := by
  unfold coeff s prob
  field_simp
  unfold edge mass
  ring

theorem leaf (p : ℝ) : moment p 1=0 := by unfold moment; ring
theorem chain (p : ℝ) : moment p 2=s p := by unfold moment s; ring
theorem fork (p : ℝ) : moment p 3=s p*(1-2*p) := by unfold moment s; ring
theorem contact (p : ℝ) : moment p 4-(moment p 2)^2=s p*(1-2*p)^2 := by
  unfold moment s
  ring

theorem theta (p c : ℝ) :
    c^7*(moment p 3)^2*(moment p 2)^4=joined p c 6 := by
  rw [fork,chain,joined]; ring

theorem kiss (p c : ℝ) :
    c^8*moment p 4*(moment p 2)^6-(c*moment p 2)^8=joined p c 7 := by
  have h := eq_add_of_sub_eq (contact p)
  rw [h,chain,joined]; ring

theorem bridge (p c : ℝ) (r : ℕ) :
    c^(r+8)*(moment p 3)^2*(moment p 2)^(r+5)=joined p c (r+7) := by
  rw [fork,chain,joined,pow_add,pow_add,pow_add,mul_pow]
  ring

theorem zero_branch (c : ℝ) (r : ℕ) : joined (1/2) c r=0 := by
  norm_num [joined]

theorem uniform (q : ℝ) (hq : q ≠ 0) (ht : 1+q ≠ 0) :
    let u := q/(1+q)
    let v := 1/q^2-1
    edge u v=1/q ∧ mass u v=2/(1+q) ∧ prob u v=1/2 ∧
    coeff u v*s (prob u v)=(1-q)/(1+q) := by
  dsimp only
  let u := q/(1+q)
  let v := 1/q^2-1
  have a : edge u v=1/q := by dsimp only [edge,u,v]; field_simp; ring
  have b : mass u v=2/(1+q) := by dsimp only [mass,u,v]; field_simp; ring
  have p : prob u v=1/2 := by unfold prob; rw [a,b]; dsimp only [u]; field_simp; ring
  refine ⟨a,b,p,?_⟩
  change coeff u v * s (prob u v) = _
  rw [p,coeff,a,b]
  dsimp only [s,v]
  field_simp
  ring

theorem cubic_remainders :
    (12:ℤ)*6=72 ∧ 7*12*(-16)+7*2*3*12=(-840:ℤ) ∧
    (42000:ℤ)+2688+504-1344=43848 := by norm_num

#print axioms binary
#print axioms centered
#print axioms cancel
#print axioms leaf
#print axioms chain
#print axioms fork
#print axioms contact
#print axioms theta
#print axioms kiss
#print axioms bridge
#print axioms zero_branch
#print axioms uniform
#print axioms cubic_remainders
end
end Cavity192
