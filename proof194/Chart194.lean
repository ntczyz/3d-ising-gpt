import Floor194
/-! Descent for the specific cubic Ising chart. An arbitrary coefficient
overring containing B[[u]] is sufficient, even when -3x is not invertible. -/
namespace Chart194
open Quotient194 Floor194 PowerSeries Finset
open scoped BigOperators
noncomputable section
variable {B A : Type*} [CommRing B] [IsDomain B] [CharZero B] [CommRing A]

def leading (B : Type*) [CommRing B] : PowerSeries B := -3*X
def scaled (r : PowerSeries (PowerSeries B)) :=
  leading (PowerSeries B)+(C (PowerSeries B) X)^2*r

theorem specialize (r : PowerSeries (PowerSeries B)) :
    sp B (scaled r)=leading B := by simp [scaled,leading,sp]

theorem cubic (embed : PowerSeries B →+* A) (inj : Function.Injective embed)
    (r : PowerSeries (PowerSeries B)) (H : PowerSeries A)
    (orig : map embed (leading (PowerSeries B)*r)=map embed (scaled r)*H)
    (d : ℕ) (s : Finset (Tag (Fin (d+1)))) (c : Tag (Fin (d+1)) → B)
    (live : s.Nonempty) (nc : ∀ p∈s,c p≠0)
    (relation : ∀ m : ℤ, (∀ p∈s,m≤weight p) → (∃ p∈s,m=weight p) →
      ∑ i, map embed (row s m c i)*iter X H i.val=0) :
    ∃ p : Fin (d+1) → Polynomial B, (∃ i,p i≠0) ∧
      ∑ i, (p i:PowerSeries B)*iter X (sp B r) i.val=0 := by
  obtain ⟨m,low,atMin,poly,alive⟩ := Floor194.normalize s c live nc
  have nz : sp B (scaled r)≠0 := by
    rw [specialize,leading]
    refine mul_ne_zero (neg_ne_zero.mpr ?_) X_ne_zero
    intro h
    have hh := congrArg (constantCoeff B) h
    rw [map_ofNat,map_zero] at hh
    exact (show (3:B)≠0 by norm_num) hh
  have lim : sp B (leading (PowerSeries B)*r)=sp B (scaled r)*sp B r := by
    rw [map_mul,specialize]
    simp [sp,leading]
  have result := Descend194.ode embed inj (constantCoeff B) X (scaled r)
    (leading (PowerSeries B)*r) H (sp B r) orig lim nz d (row s m c)
    poly alive (by simpa only [map_X] using relation m low atMin)
  simpa only [map_X] using result

#print axioms specialize
#print axioms cubic
end
end Chart194
