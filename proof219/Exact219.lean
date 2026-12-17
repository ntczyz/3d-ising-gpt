import Bank219
import Mathlib.RingTheory.PowerSeries.Inverse
set_option autoImplicit false
namespace Port219
open PowerSeries
variable {R : Type} [CommRing R]

theorem liftUnit : ∃J, usable (X : PowerSeries R) J := by
  refine ⟨fun x=>invOfUnit x 1,?_⟩
  intro x h
  obtain ⟨a,rfl⟩ := h
  rw [mul_comm]
  apply mul_invOfUnit
  simp

theorem firstCoeff (d : ℕ) (x y a : PowerSeries R) (h : leading X d x y a) :
    coeff R d y-coeff R d x=constantCoeff R a := by
  obtain ⟨z,h⟩ := h
  rw [←map_sub,h]
  have q := coeff_X_pow_mul (a+X^2*z) d 0
  rw [zero_add,coeff_zero_eq_constantCoeff] at q
  rw [q]
  simp

theorem allEarlier (d : ℕ) (x y a : PowerSeries R) (h : leading X d x y a)
    (n : ℕ) (j : n<d) : coeff R n y=coeff R n x := by
  have q : X^d ∣ y-x := by obtain ⟨z,h⟩ := h; exact ⟨_,h⟩
  have w := X_pow_dvd_iff.mp q n j
  rw [map_sub] at w
  exact sub_eq_zero.mp w

theorem exactBank (l d n : ℕ) (J : PowerSeries R→PowerSeries R)
    (b : Bank (PowerSeries R) n) (h : b.well X d) (u : usable X J) (pos : 1≤l) :
    (∀k<d+n*l,coeff R k (b.read X J l true)=coeff R k (b.read X J l false)) ∧
    coeff R (d+n*l) (b.read X J l true)-coeff R (d+n*l) (b.read X J l false)=
    constantCoeff R b.diff := by
  have e := bankLead _ _ _ _ b h u pos
  exact ⟨allEarlier _ _ _ _ e,firstCoeff _ _ _ _ e⟩

#print axioms liftUnit
#print axioms firstCoeff
#print axioms allEarlier
#print axioms exactBank
end Port219
