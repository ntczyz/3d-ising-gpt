import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Flight100

-- b=a-1 excludes the empty transverse run when the axial sign reverses.
-- p and q mark positive and negative axial steps; p*q=t^2.
theorem summed_kernel {R : Type*} [CommRing R] (a p q : R) :
    let b := a-1
    let det := (1-a*p)*(1-a*q)-b^2*p*q
    det = 1-a*(p+q)+(2*a-1)*p*q ∧
      a*det + a^2*(p*(1-a*q+b*q)+q*(1-a*p+b*p))=a*(1-p*q) := by
  constructor <;> ring

-- h is the smaller characteristic root divided by a*t.
theorem relative_root {R : Type*} [CommRing R] (a t h : R)
    (root : h*(1+(2*a-1)*t^2)-a^2*t^2*h^2=1) :
    (h-1)*(1-a^2*t^2*h)=(a-1)^2*t^2*h := by
  calc
    _ = (a-1)^2*t^2*h + ((h*(1+(2*a-1)*t^2)-a^2*t^2*h^2)-1) := by ring
    _ = _ := by rw [root]; ring

theorem endpoint_gap {R : Type*} [CommRing R] (a t h : R) :
    1-t^2-(1+(2*a-1)*t^2-2*a^2*t^2*h)=2*a*(a*h-1)*t^2 := by ring

theorem small_shift (e q u : ℝ)
    (h : e*q=u) (e0 : 0≤e) (q0 : (1:ℝ)/2 ≤ q) :
    e ≤ 2*u := by nlinarith [mul_nonneg e0 (sub_nonneg.mpr q0)]

-- Common dominated mass controls L1 distance of two positive kernels.
theorem common_mass (a b l : ℝ) (ha : l≤a) (hb : l≤b) :
    |a-b|≤a+b-2*l := by
  rw [abs_le]
  constructor <;> linarith

end Flight100
