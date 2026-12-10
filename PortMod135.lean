import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace PortMod135

/-- Reuse mathlib's root count for each finite-field certificate. -/
theorem sample_unique {F : Type*} [Field F] (g : Polynomial F)
    (sample : Fin 236 → F) (hi : Function.Injective sample)
    (zero : ∀ i, g.eval (sample i)=0) (degree : g.natDegree≤234) : g=0 :=
  Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g hi zero
    (by simpa using (lt_of_le_of_lt degree (by decide : 234<236)))

/-- End of the integer lift once the product of distinct primes divides the difference. -/
theorem lift_unique (x y M : ℤ) (dvd : M ∣ x-y)
    (height : (x-y).natAbs<M.natAbs) : x=y :=
  sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd height)

theorem certificate_height :
    (487362683914909880025815096311624347468626124124990676367762461656676:ℕ)
      +113955560347415105827049671660684772638877256 <
    50000017*50000021*50000047*50000059*50000063*50000101*50000131*50000141*50000161 := by
  decide

def numerator : List ℤ :=
  [51,81461,6952047,198677322,2950665489,27689679779,183130477531,914043415038,
   3605849657738,11617255483056,31309040487222,71861938885754,142394344576381,
   246109837947413,373911520357111,502180450206222,598506454867998,634403695977062,
   598506454867998,502180450206222,373911520357111,246109837947413,142394344576381,
   71861938885754,31309040487222,11617255483056,3605849657738,914043415038,
   183130477531,27689679779,2950665489,198677322,6952047,81461,51]

def gaussian : List ℤ → ℤ × ℤ
  | [] => (0,0)
  | n::ns => let p := gaussian ns; (n-p.2,p.1)
def horner {R : Type*} [CommRing R] (q : R) : List ℤ → R
  | [] => 0
  | n::ns => n+q*horner q ns

theorem horner_i {R : Type*} [CommRing R] (q : R) (hq : q^2 = -1) (l : List ℤ) :
    horner q l = (gaussian l).1+(gaussian l).2*q := by
  induction l with
  | nil => simp [horner,gaussian]
  | cons n ns ih =>
    simp only [horner,gaussian,ih,Int.cast_sub]
    generalize (gaussian ns).1=a
    generalize (gaussian ns).2=b
    calc
      _ = (n:R)+(a:R)*q+(b:R)*q^2 := by ring
      _ = _ := by rw [hq]; ring

theorem num_i : gaussian numerator = (0,-8192) := by decide

/-- Clear the regular part of the denominator at a primitive fourth root. -/
theorem fourth_residue {R : Type*} [CommRing R] (q : R) (h : q^2 = -1) :
    (1-q^2)*horner q numerator = 8*((1-q)^13*(1+q)^9*(1+q+q^2)^5) := by
  have hm : (1-q)*(1+q) = 2 := by
    rw [show (1-q)*(1+q)=1-q^2 by ring, h]; ring
  have hf : (1-q)^4 = -4 := by
    calc
      _ = (1-2*q+q^2)^2 := by ring
      _ = 4*q^2 := by conv_lhs => rw [h]
                      ring
      _ = _ := by rw [h]; ring
  have h5 : q^5=q := by rw [show q^5=(q^2)^2*q by ring,h]; ring
  rw [show (1-q)^13*(1+q)^9=(1-q)^4*((1-q)*(1+q))^9 by ring,
      hm,hf,horner_i q h,num_i,h]
  rw [show 1+q+(-1)=q by ring,h5]
  norm_num
  ring

#print axioms sample_unique
#print axioms lift_unique
#print axioms certificate_height
#print axioms fourth_residue
end PortMod135
