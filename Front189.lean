import Renew189

/-! Activating the outer vertical lines changes the terminal amplitude
from the independent-column spike e to p. Both directions are checked
for an abstract convolution and a free inverse as in Renew189. -/
namespace Front189
open Renew189
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (K : V →ₗ[R] V)
variable {A S : V →ₗ[R] V} {p q e : V} {P Q : V →ₗ[R] R}
variable {x c mn m0 m1 m2 : R}

structure Extended (A S : V →ₗ[R] V) (p q e : V) (P Q : V →ₗ[R] R)
    (x c mn m0 m1 m2 : R) : Prop where
  toMoments : Moments A S p q P Q x c m0 m1 m2
  pe : x*P (A (S e))=mn-c
  qe : x*Q (A (S e))=m0-1

def change (S : V →ₗ[R] V) (p q e : V) (u v : R) := S (u • p + v • q - e)

theorem coordinates (M : Extended A S p q e P Q x c mn m0 m1 m2) (u v : R) :
    x*P (A (change S p q e u v)) = (m0-1)*u + (m1-1)*v - (mn-c) ∧
    x*Q (A (change S p q e u v)) = (m1-1)*u + (m2-c)*v - (m0-1) := by
  obtain ⟨h,k⟩ := Renew189.coordinates M.toMoments u v
  simp only [change,map_sub,mul_sub]
  simp only [response] at h k
  rw [h,k,M.pe,M.qe]
  exact ⟨rfl,rfl⟩

theorem from_free (M : Extended A S p q e P Q x c mn m0 m1 m2) (u v : R)
    (first : m1*u+m2*v=m0) (second : (m0-1)*u+m1*v=mn-c)
    (free : ∀ w, S w=w+x • K (A (S w))) :
    change S p q e u v = p-e+x • corrected K p q P Q c (A (change S p q e u v)) := by
  obtain ⟨a,b⟩ := coordinates M u v
  have left : u=1-x*(Q (A (change S p q e u v))-c*P (A (change S p q e u v))) := by
    linear_combination first-c*second+b-c*a
  have right : v= -x*P (A (change S p q e u v)) := by
    linear_combination second+a
  calc
    _ = u • p+v • q-e+x • K (A (change S p q e u v)) := free _
    _ = _ := by
      have step := congrArg₂ (fun l r : R => l • p + r • q) left right
      dsimp only at step
      rw [step]
      simp only [corrected,smul_sub,sub_smul,one_smul,mul_smul,neg_smul]
      abel

theorem from_interacting (M : Extended A S p q e P Q x c mn m0 m1 m2)
    (free : ∀ w, S (w-x • K (A w))=w)
    (F : V) (interact : F=p-e+x • corrected K p q P Q c (A F)) :
    ∃ u v : R, F=change S p q e u v ∧ m1*u+m2*v=m0 ∧ (m0-1)*u+m1*v=mn-c := by
  let u := 1-x*(Q (A F)-c*P (A F))
  let v := -x*P (A F)
  have h : F-x • K (A F) = u • p+v • q-e := by
    have a := congrArg (fun z => z-x • K (A F)) interact
    refine a.trans ?_
    simp only [u,v,corrected,smul_sub,sub_smul,one_smul,mul_smul,neg_smul]
    abel
  have t : F=change S p q e u v := by rw [change,← h,free]
  refine ⟨u,v,t,?_⟩
  obtain ⟨a,b⟩ := coordinates M u v
  rw [← t] at a b
  constructor
  · dsimp only [u,v] at a b ⊢
    linear_combination -b
  · dsimp only [u,v] at a b ⊢
    linear_combination -a

def source (c mn m0 m1 m2 : R) := c*(m1^2-m0*m2)+mn*m2-m0*m1

theorem read {s y u v : R} (first : m1*u+m2*v=m0) (second : (m0-1)*u+m1*v=mn-c)
    (cosine : 2*s*y= -(1-s^2)*(m0*u+m1*v-mn)) :
    2*s*determinant m0 m1 m2*y=(1-s^2)*source c mn m0 m1 m2 := by
  have a : determinant m0 m1 m2*u=m1*m0-m2*(mn-c) := by
    unfold determinant
    linear_combination m1*first-m2*second
  have b : 2*s*y=(1-s^2)*(c-u) := by
    linear_combination cosine-(1-s^2)*second
  unfold determinant source at *
  linear_combination (m1^2-(m0-1)*m2)*b-(1-s^2)*a

#print axioms coordinates
#print axioms from_free
#print axioms from_interacting
#print axioms read
end Front189
