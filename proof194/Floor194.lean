import Descend194
/-! The common lowest u exponent of operator coefficients after t=xu,
W=u^(-3) cannot disappear. Ordinary polynomials suffice after clearing
rational denominators. A tag records derivative index and the two exponents. -/
namespace Floor194
open PowerSeries Finset
open scoped BigOperators
noncomputable section
variable {B I : Type*} [CommRing B] [DecidableEq I]

abbrev Tag (I : Type*) := I × ℕ × ℕ

def weight (p : Tag I) : ℤ := (p.2.1:ℤ)-3*p.2.2

def digit (m : ℤ) (c : Tag I → B) (p : Tag I) : PowerSeries B :=
  C B (c p)*X^(weight p-m).toNat

def row (s : Finset (Tag I)) (m : ℤ) (c : Tag I → B) (i : I) :
    PowerSeries (PowerSeries B) :=
  ∑ p ∈ s, if p.1=i then C (PowerSeries B) (digit m c p) * X^p.2.1 else 0

abbrev sp (B : Type*) [CommRing B] := PowerSeries.map (constantCoeff B)

theorem polynomial (s : Finset (Tag I)) (m : ℤ) (c : Tag I → B) (i : I) :
    ∃ h : Polynomial B,(h : PowerSeries B)=sp B (row s m c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [row,sp]⟩
  | @insert p s hp ih =>
    obtain ⟨h,hh⟩ := ih
    unfold row at hh ⊢
    rw [sum_insert hp,map_add,←hh]
    by_cases e : p.1=i
    · refine ⟨Polynomial.C (constantCoeff B (digit m c p))*Polynomial.X^p.2.1+h,?_⟩
      simp [sp,e]
    · exact ⟨h,by simp [e]⟩

theorem pivot (s : Finset (Tag I)) (c : Tag I → B) (p : Tag I) (hp : p∈s)
    (low : ∀ z∈s, weight p≤weight z) :
    coeff B p.2.1 (sp B (row s (weight p) c p.1))=c p := by
  unfold row sp
  rw [map_sum,map_sum,sum_eq_single_of_mem p hp]
  · simp [digit,coeff_C_mul_X_pow]
  · intro z hz hne
    by_cases a : z.1=p.1
    · rw [if_pos a,map_mul,map_C,map_pow,map_X,coeff_C_mul_X_pow]
      by_cases b : p.2.1=z.2.1
      · rw [if_pos b]
        have strict : weight p<weight z := by
          apply lt_of_le_of_ne (low z hz)
          intro eq
          apply hne
          apply Prod.ext a
          apply Prod.ext b.symm
          unfold weight at eq
          omega
        have hpos : (weight z-weight p).toNat ≠ 0 :=
          by
            intro eq
            have cast := Int.toNat_of_nonneg (sub_nonneg.mpr strict.le)
            rw [eq,Int.ofNat_zero] at cast
            exact (sub_pos.mpr strict).ne cast
        simp [digit,zero_pow hpos]
      · rw [if_neg b]
    · simp [a]

theorem normalize (s : Finset (Tag I)) (c : Tag I → B)
    (live : s.Nonempty) (nc : ∀ p∈s,c p≠0) :
    ∃ m : ℤ, (∀ p∈s,m≤weight p) ∧ (∃ p∈s,m=weight p) ∧
      (∀ i, ∃ h : Polynomial B,(h:PowerSeries B)=sp B (row s m c i)) ∧
      ∃ i,sp B (row s m c i)≠0 := by
  obtain ⟨p,hp,low⟩ := exists_min_image s weight live
  refine ⟨weight p,low,⟨p,hp,rfl⟩,polynomial _ _ _,p.1,?_⟩
  intro e
  apply nc p hp
  rw [←pivot s c p hp low,e,map_zero]

#print axioms polynomial
#print axioms pivot
#print axioms normalize
end
end Floor194
