import Exact219
import Rate219
set_option autoImplicit false
namespace Port219
open PowerSeries
abbrev Series := PowerSeries ℤ

theorem leadCongr {R : Type} [CommRing R] {n : ℕ} {x y a t : R}
    (h : leading t n x y a) : t^n ∣ y-x := by
  obtain ⟨z,p⟩ := h
  exact ⟨_,p⟩

theorem productCongr {R : Type} [CommRing R] {t x y z w : R}
    (hx : t ∣ y-x) (hz : t ∣ w-z) : t ∣ y*w-x*z := by
  rw [show y*w-x*z=(y-x)*w+x*(w-z) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hz _)

theorem withFeedback {R : Type} [CommRing R] {u v p q a t : R} {n : ℕ}
    (h : leading t n u v a) (j : t^n ∣ q-p) :
    leading t n (u+t^2*p) (v+t^2*q) a := by
  obtain ⟨w,h⟩ := h
  obtain ⟨z,j⟩ := j
  refine ⟨w+z,?_⟩
  linear_combination h + t^2*j

theorem scaledEntry (e d n : ℕ) (f : Series) :
    coeff ℤ (n+d) (X^d * (2^e*f))=2^e * coeff ℤ n f := by
  rw [coeff_X_pow_mul]
  have k : C ℤ ((2:ℤ)^e)=(2:Series)^e := by simp
  rw [←k,coeff_C_mul]

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] {n r : ℕ}

-- K is the row signed by (-1)^s. G is any integral correction that
-- respects congruence in the controls. No independence of G is assumed.
theorem seriesCapacity (s d : I→ℕ) (sr : ∀i,s i≤r) (state : Data r n s→U)
    (K A G : Data r n s→I→Series)
    (form : ∀x i,K x i=X^(d i)*(2^(s i)*(A x i+X^2*G x i)))
    (digit : ∀x y k,earlier x y k→∀i,
       leading X (2*k.val) (A x i) (A y i) (C ℤ ((y k i).val-(x k i).val : ℤ)))
    (regular : ∀x y j,(∀i,X^j ∣ A y i-A x i)→∀i,X^j ∣ G y i-G x i)
    (seen : ∀x y,state x=state y→∀k:Fin n,∀i,
       coeff ℤ (2*k.val+d i) (K x i) ≡ coeff ℤ (2*k.val+d i) (K y i) [ZMOD (2:ℤ)^r]) :
    2^((∑i,(r-s i))*n) ≤ Fintype.card U := by
  apply triangularLower r s sr state (fun x k i=>coeff ℤ (2*k.val+d i) (K x i)) _ seen
  intro x y k same i
  have h := digit x y k same
  have f := regular x y _ (fun a=>leadCongr (h a)) i
  have w := firstCoeff _ _ _ _ (withFeedback (h i) f)
  rw [constantCoeff_C] at w
  let L := coeff ℤ (2*k.val) (A x i+X^2*G x i)
  refine ⟨L-(x k i).val,?_,?_⟩
  · dsimp only
    rw [form,scaledEntry,add_comm ((x k i).val:ℤ),sub_add_cancel]
  · dsimp only
    have e : coeff ℤ (2*k.val) (A y i+X^2*G y i)=(y k i).val+(L-(x k i).val) := by
      dsimp only [L]
      linear_combination w
    rw [form,scaledEntry,e]

#print axioms leadCongr
#print axioms productCongr
#print axioms withFeedback
#print axioms scaledEntry
#print axioms seriesCapacity
end Port219
