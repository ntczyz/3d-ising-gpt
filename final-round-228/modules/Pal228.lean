import First228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem numeratorDiv (n:ℕ) (h:0<n) : (1-X)^n ∣ numerator n := by
  obtain ⟨Q,e⟩ := dividesOne _ numeratorVanish
  let a := 2*(Fintype.card (Tor (2*n+3)):ℝ)
  apply dividesRate (fun x=>(a*fromZ x Q)^n) ((continuous_const.mul (zContinuous Q)).pow n)
  intro x hx
  have u := valueBound n h (√x) (sqrt_nonneg x) (Real.sqrt_le_one.mpr hx.2.le)
  rw [sq_sqrt hx.1.le,e,map_mul,map_sub,map_one,fromZX,mul_left_comm] at u
  rw [←mul_pow]
  exact u

/-- Dividing by (X-1)^n is monic even for odd n. The prefactor restores the sign. -/
def pal (n:ℕ) : Polynomial ℤ :=
  (-1)^n*(numerator n /ₘ (X-1)^n)

theorem palEq (n:ℕ) (h:0<n) : numerator n=(1-X)^n*pal n := by
  have g : ((X-1)^n:Polynomial ℤ).Monic := by
    simpa only [map_one] using (monic_X_sub_C (1:ℤ)).pow n
  obtain ⟨R,v⟩ := numeratorDiv n h
  have d : (X-1)^n ∣ numerator n := by
    refine ⟨(-1)^n*R,?_⟩
    rw [←mul_assoc,←mul_pow,show (X-1)*(-1:Polynomial ℤ)=1-X by ring,v]
  have t := modByMonic_add_div (numerator n) g
  rw [(modByMonic_eq_zero_iff_dvd g).mpr d,zero_add] at t
  rw [pal,←mul_assoc,←mul_pow,show (1-X)*(-1:Polynomial ℤ)=X-1 by ring,t]

theorem palDegree (n:ℕ) (h:0<n) : (pal n).natDegree≤2*n := by
  by_cases z:pal n=0
  · simp [z]
  have a : (1-X:Polynomial ℤ)≠0 := by
    rw [←neg_sub,neg_ne_zero]
    simpa only [map_one] using X_sub_C_ne_zero (1:ℤ)
  have b : (1-X:Polynomial ℤ).natDegree=1 := by
    rw [←neg_sub,natDegree_neg]
    simpa only [map_one] using natDegree_X_sub_C (1:ℤ)
  have t := numeratorDegree n
  rw [palEq n h,natDegree_mul (pow_ne_zero n a) z,natDegree_pow,b] at t
  omega

theorem palPhysical (q:ℝ) (n:ℕ) (h:0<n) :
    table q n=2*((1-q^2)/4)^n*fromZ (q^2) (pal n) := by
  have t := numeratorExact q n h
  rw [palEq n h,map_mul,map_pow,map_sub,map_one,fromZX] at t
  rw [div_pow]
  field_simp
  linarith only [t]

theorem palNonneg (q:ℝ) (h:0≤q) (u:q<1) (n:ℕ) (l:0<n) : 0≤fromZ (q^2) (pal n) := by
  have t := ((boundedTable q h u.le) n l).1
  rw [palPhysical _ _ l] at t
  have a : 0<1-q^2 := by nlinarith only [h,u]
  exact nonneg_of_mul_nonneg_right t (by positivity)

#print axioms numeratorDiv
#print axioms palEq
#print axioms palDegree
#print axioms palPhysical
#print axioms palNonneg

end Audit228
end
