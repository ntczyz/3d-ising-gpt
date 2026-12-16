import Quotient194
/-! A relation vanishing in a larger coefficient ring descends to the
special fiber, with no inverse of the specialized denominator. -/
namespace Descend194
open Quotient194 PowerSeries
open scoped BigOperators
noncomputable section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

def lifted (v q b : PowerSeries R) (d : ℕ)
    (p : Fin (d+1) → PowerSeries R) : PowerSeries R :=
  ∑ i,p i*q^(d-i.val)*numerator v q b i.val

theorem evaluate (f : R →+* A) (v q b : PowerSeries R) (d : ℕ)
    (p : Fin (d+1) → PowerSeries R) (h : PowerSeries A)
    (eq : map f b=map f q*h) :
    map f (lifted v q b d p) =
      (map f q)^(d+1) * ∑ i, map f (p i)*iter (map f v) h i.val := by
  rw [lifted,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,map_pow,mapped f v q b h eq]
  have tot : d-i.val+(i.val+1)=d+1 := by omega
  have id : (map f q)^(d-i.val)*(map f q)^(i.val+1)=(map f q)^(d+1) := by
    rw [←pow_add,tot]
  rw [←id]
  ring

theorem descent [IsDomain B] (embed : R →+* A) (inj : Function.Injective embed)
    (sp : R →+* B) (v q b : PowerSeries R)
    (H : PowerSeries A) (r : PowerSeries B)
    (original : map embed b=map embed q*H)
    (limit : map sp b=map sp q*r) (nonzero : map sp q≠0)
    (d : ℕ) (p : Fin (d+1) → PowerSeries R)
    (eq : ∑ i, map embed (p i)*iter (map embed v) H i.val=0) :
    ∑ i, map sp (p i)*iter (map sp v) r i.val=0 := by
  have empty : lifted v q b d p=0 := by
    apply inj_series embed inj
    rw [evaluate embed v q b d p H original,eq,mul_zero,map_zero]
  have atZero := congrArg (map sp) empty
  rw [evaluate sp v q b d p r limit,map_zero] at atZero
  exact (mul_eq_zero.mp atZero).resolve_left (pow_ne_zero _ nonzero)

theorem ode [IsDomain B] (embed : R →+* A) (inj : Function.Injective embed)
    (sp : R →+* B) (v q b : PowerSeries R)
    (H : PowerSeries A) (r : PowerSeries B)
    (original : map embed b=map embed q*H)
    (limit : map sp b=map sp q*r) (nonzero : map sp q≠0)
    (d : ℕ) (p : Fin (d+1) → PowerSeries R)
    (poly : ∀ i,∃ c : Polynomial B, (c:PowerSeries B)=map sp (p i))
    (alive : ∃ i,map sp (p i)≠0)
    (eq : ∑ i, map embed (p i)*iter (map embed v) H i.val=0) :
    ∃ c : Fin (d+1) → Polynomial B, (∃ i,c i≠0) ∧
      ∑ i,(c i:PowerSeries B)*iter (map sp v) r i.val=0 := by
  choose c hc using poly
  refine ⟨c,?_,?_⟩
  · obtain ⟨i,hi⟩ := alive
    refine ⟨i,fun h => hi ?_⟩
    rw [←hc,h]
    simp
  · simp only [hc]
    exact descent embed inj sp v q b H r original limit nonzero d p eq

#print axioms ode

#print axioms evaluate
#print axioms descent
end
end Descend194
