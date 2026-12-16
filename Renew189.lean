import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Two-contact renewal. All coefficients commute. V can be a space
of sequences. K is the free convolution, L the same-column kernel.
M0,M1,M2 denote three scalar moments of the free propagator S. -/
namespace Renew189
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (K L A S : V →ₗ[R] V)
variable (p q : V) (P Q : V →ₗ[R] R) (x c : R)

def corrected (K : V →ₗ[R] V) (p q : V) (P Q : V →ₗ[R] R) (c : R) (v : V) :=
    K v - P v • q - (Q v-c*P v) • p

def response (S : V →ₗ[R] V) (p q : V) (u v : R) := S (u • p + v • q)

structure Moments (A S : V →ₗ[R] V) (p q : V) (P Q : V →ₗ[R] R)
    (x c m0 m1 m2 : R) : Prop where
  pp : x*P (A (S p))=m0-1
  pq : x*P (A (S q))=m1-1
  qp : x*Q (A (S p))=m1-1
  qq : x*Q (A (S q))=m2-c

variable {A S p q P Q x c} {m0 m1 m2 : R}

theorem coordinates (M : Moments A S p q P Q x c m0 m1 m2) (u v : R) :
    x*P (A (response S p q u v)) = (m0-1)*u + (m1-1)*v ∧
    x*Q (A (response S p q u v)) = (m1-1)*u + (m2-c)*v := by
  simp only [response,map_add,map_smul,smul_eq_mul]
  constructor
  · linear_combination u*M.pp+v*M.pq
  · linear_combination u*M.qp+v*M.qq

theorem rank_update (M : Moments A S p q P Q x c m0 m1 m2) (u v : R)
    (first : m1*u+m2*v=1) (second : (m0-1)*u+m1*v=0) :
    u=1-x*(Q (A (response S p q u v))-c*P (A (response S p q u v))) ∧
    v= -x*P (A (response S p q u v)) := by
  obtain ⟨s,t⟩ := coordinates M u v
  constructor
  · linear_combination first-c*second+t-c*s
  · linear_combination second+s

theorem from_free (M : Moments A S p q P Q x c m0 m1 m2) (u v : R)
    (first : m1*u+m2*v=1) (second : (m0-1)*u+m1*v=0)
    (free : ∀ w, S w=w+x • K (A (S w))) :
    response S p q u v = p+x • corrected K p q P Q c (A (response S p q u v)) := by
  obtain ⟨e,f⟩ := rank_update M u v first second
  calc
    _ = u • p+v • q+x • K (A (response S p q u v)) := free _
    _ = _ := by
      have step := congrArg₂ (fun l r : R => l • p + r • q) e f
      dsimp only at step
      rw [step]
      simp only [corrected,smul_sub,sub_smul,one_smul,mul_smul,neg_smul]
      abel

theorem from_interacting (M : Moments A S p q P Q x c m0 m1 m2)
    (free : ∀ w, S (w-x • K (A w))=w)
    (F : V) (interact : F=p+x • corrected K p q P Q c (A F)) :
    ∃ u v : R, F=response S p q u v ∧ m1*u+m2*v=1 ∧ (m0-1)*u+m1*v=0 := by
  let u := 1-x*(Q (A F)-c*P (A F))
  let v := -x*P (A F)
  have e : F-x • K (A F) = u • p+v • q := by
    have h := congrArg (fun z => z-x • K (A F)) interact
    refine h.trans ?_
    simp only [u,v,corrected,smul_sub,sub_smul,one_smul,mul_smul,neg_smul]
    abel
  have t : F=response S p q u v := by rw [response,← e,free]
  refine ⟨u,v,t,?_⟩
  obtain ⟨a,b⟩ := coordinates M u v
  rw [← t] at a b
  constructor
  · dsimp only [u,v] at a b ⊢
    linear_combination -b
  · dsimp only [u,v] at a b ⊢
    linear_combination -a

def determinant (m0 m1 m2 : R) := m1^2-(m0-1)*m2
theorem cramer (u v : R) (first : m1*u+m2*v=1) (second : (m0-1)*u+m1*v=0) :
    determinant m0 m1 m2*u=m1 ∧ determinant m0 m1 m2*v=1-m0 := by
  unfold determinant
  constructor
  · linear_combination m1*first-m2*second
  · linear_combination m1*second-(m0-1)*first

theorem neighbour {u v s y : R}
    (second : (m0-1)*u+m1*v=0)
    (cosine : 2*s*y=(1+s^2)-(1-s^2)*(m0*u+m1*v)) :
    2*s*y=(1+s^2)-(1-s^2)*u := by
  linear_combination cosine-(1-s^2)*second

#print axioms coordinates
#print axioms rank_update
#print axioms from_free
#print axioms from_interacting
#print axioms cramer
#print axioms neighbour
end Renew189
