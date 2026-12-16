import Orbit208
import Mathlib.Tactic.NormNum

namespace Saturate208
variable {B F : Type} [CommRing B] [CommRing F]

/-- All divisions by 4 happen before reducing. Here u=z², b=z*C₂,
    c=z*C₃, E=z*H/4. This even allows E to be constructed afterwards. -/
theorem axial_bit [IsDomain B] [CharZero B] [IsDomain F]
    (red : B →+* F) (h2 : (2:F) = 0) {u b c a E x y : B}
    (hu : red (1-u) ≠ 0)
    (he : 4*(1-u)*E = 3*(c-u)) (h8 : c-2*b+u=8*x)
    (h4 : u-b=2*(1+u)*a+4*y) : red E = red a := by
  have ht : (1-u)*(E-a) = 2*(3*(x-y)-2*a-u*a) := by
    apply mul_left_cancel₀ (by norm_num : (4:B) ≠ 0)
    calc
      _ = 4*(1-u)*E-4*(1-u)*a := by ring
      _ = _ := by
        rw [he,show c-u=(c-2*b+u)-2*(u-b) by ring,h8,h4]
        ring
  have hz := congrArg red ht
  rw [map_mul,map_sub red E a,map_mul,map_ofNat,h2,zero_mul] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu)

theorem square_sum (h2 : (2:F) = 0) (x y : F) : (x+y)^2 = x^2+y^2 := by
  rw [add_sq,h2,zero_mul,zero_mul,add_zero]

theorem orbit_rel (h2 : (2:F) = 0) (x : F) (n : ℕ) :
    (orbit x n)^2+orbit x n = x+x^(2^n) := by
  induction n with
  | zero =>
    simp only [orbit,pow_zero,pow_one,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    rw [←two_mul,h2,zero_mul]
  | succ n ih =>
    rw [orbit,square_sum h2,pow_succ 2 n,pow_mul x]
    calc
      _ = ((orbit x n)^2+orbit x n) + x^(2^n) + (x^(2^n))^2 := by ring
      _ = _ := by rw [ih,add_assoc x,←two_mul,h2,zero_mul,add_zero]

theorem orbit_as (h2 : (2:F) = 0) (w : F) (n : ℕ) (ht : w^(2^(n+1))=0) :
    (orbit (w^2) n + orbit (w^3) n)^2 + (orbit (w^2) n + orbit (w^3) n) = w^2+w^3 := by
  have e : (w^2)^(2^n)=0 := by
    rw [←pow_mul,mul_comm,←pow_succ]
    exact ht
  have f : (w^3)^(2^n)=0 := by
    rw [pow_succ w 2,mul_pow,e,zero_mul]
  rw [square_sum h2,add_add_add_comm,orbit_rel h2,orbit_rel h2,e,f,add_zero,add_zero]

theorem residue_AS (h2 : (2:F) = 0) {y s : F} (hs : s^2 + s = y^3 + y) :
    ((s+y)^2)^2+(s+y)^2=y^6+y^4 := by
  have hm : (s+y)^2+(s+y)=y^3+y^2 := by
    rw [square_sum h2,add_add_add_comm,hs]
    calc
      _ = y^3+y^2+2*y := by ring
      _ = _ := by rw [h2,zero_mul,add_zero]
  rw [←square_sum h2,hm,square_sum h2]
  ring

theorem primary_tower [IsDomain F] (h2 : (2:F) = 0) {y s A : F}
    (h : A^2+A=y^6+y^4) (hs : s^2 + s = y^3 + y) :
    A = (s+y)^2 ∨ A = (s+y)^2+1 := by
  let a := (s+y)^2
  have he : a^2+a = y^6+y^4 := residue_AS h2 hs
  have hf : (A-a)*(A-(a+1)) = 0 := by
    calc
      _ = (A^2+A) - (a^2+a) + 2*(a^2+a-A*a-A) := by ring
      _ = _ := by rw [h,he,h2,zero_mul,sub_self,add_zero]
  exact (mul_eq_zero.mp hf).imp sub_eq_zero.mp sub_eq_zero.mp

#print axioms axial_bit
#print axioms orbit_rel
#print axioms orbit_as
#print axioms residue_AS
#print axioms primary_tower
end Saturate208
