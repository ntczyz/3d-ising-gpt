import Gauss92

namespace Decimate93

-- Squaring the normal form a+b*z in the quadratic transverse extension.
theorem square_coordinates {R : Type*} [CommRing R] [CharP R 2]
    (a b z h : R) (rel : z^2=h*z+1) :
    (a+b*z)^2=(a^2+b^2)+(h*b^2)*z := by
  rw [add_pow_char,mul_pow,rel]
  ring

-- No finite transverse Laurent mode disappears after dilation.
theorem square_kernel {R : Type*} [CommRing R] [IsDomain R]
    (a b h : R) (nh : h≠0) :
    a^2+b^2=0 ∧ h*b^2=0 ↔ a=0 ∧ b=0 := by
  constructor
  · rintro ⟨s,t⟩
    have hb : b=0 := by
      have := (mul_eq_zero.mp t).resolve_left nh
      exact pow_eq_zero this
    simp [hb] at s
    exact ⟨s,hb⟩
  · rintro ⟨rfl,rfl⟩
    simp

-- The preimage of a dilated visible source has even augmentation.
theorem doubled_witness {R : Type*} [CommRing R] (A w : R) :
    (A*w)^2=A*(A*w^2) := by ring

-- Orthogonality for the Fourier inversion of the slab marginal.
def sign (a b : Bool) : ℤ := if a && b then -1 else 1

theorem orthogonal {I : Type*} [Fintype I] [DecidableEq I]
    (s r : I → Bool) :
    (∑ t : I → Bool, (∏ i, sign (s i) (t i)) * (∏ i, sign (r i) (t i))) =
      if s=r then (2:ℤ)^Fintype.card I else 0 := by
  classical
  have localSign (a b c : Bool) : sign a c * sign b c = sign (xor a b) c := by
    cases a <;> cases b <;> cases c <;> decide
  simp_rw [← Finset.prod_mul_distrib,localSign]
  unfold sign
  rw [Gauss92.character_sum]
  have equiv : (∀ i, xor (s i) (r i)=false) ↔ s=r := by
    constructor
    · intro h
      funext i
      have v := h i
      cases hs : s i <;> cases hr : r i <;> simp_all
    · rintro rfl i
      cases s i <;> rfl
  simp only [equiv]

theorem three_planes {R : Type*} [CommRing R] [CharP R 2] (u v w h : R) :
    (u+w=0 ∧ v+h*w=0) ↔ (u=w ∧ v=h*w) := by
  have twice (a : R) : a+a=0 := by
    have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
    rw [← two_mul,h2,zero_mul]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · calc
        u = u+(w+w) := by rw [twice,add_zero]
        _ = w := by rw [← add_assoc,a,zero_add]
    · calc
        v = v+(h*w+h*w) := by rw [twice,add_zero]
        _ = h*w := by rw [← add_assoc,b,zero_add]
  · rintro ⟨rfl,rfl⟩
    exact ⟨twice _,twice _⟩

-- Neighbours of the endpoints of an oriented horizontal edge, in the
-- coordinate ordering documented in Resume93. The identity is the only matching.
def allowed (a b : Fin 4) : Bool := a==0 || b==1 || a==b
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem unique_matching : ∀ f : Fin 4 → Fin 4,
    Function.Bijective f → (∀ i, allowed i (f i)=true) → ∀ i, f i=i := by decide

end Decimate93
