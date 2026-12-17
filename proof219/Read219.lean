import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.PowerSeries.Inverse
set_option autoImplicit false
namespace Port219
open Finset PowerSeries
variable {V R : Type} [CommRing R]

theorem topMatch (s : Finset V) (f g : Finset V → R)
    (p : ∀a⊆s,(∑b∈a.powerset,f b)=∑b∈a.powerset,g b) : f s = g s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have h := p s (Subset.refl _)
    have m : s∈s.powerset := mem_powerset.mpr (Subset.refl _)
    rw [←sum_erase_add _ f m,←sum_erase_add _ g m] at h
    have e : (∑t∈s.powerset.erase s,f t)=∑t∈s.powerset.erase s,g t := by
      apply sum_congr rfl
      intro t q
      obtain ⟨a,b⟩ := mem_erase.mp q
      have z := mem_powerset.mp b
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨z,a⟩) (fun u hu=>p u (Subset.trans hu z))
    rw [e] at h
    exact add_left_cancel h

noncomputable def read (j : Finset V→ℕ) (f : Finset V→PowerSeries R) (a : Finset V) :=
  ∑b∈a.powerset,X^(j b)*f b

theorem readCoeff (s : Finset V) (j : Finset V→ℕ)
    (f g : Finset V→PowerSeries R) (N : ℕ)
    (p : ∀a⊆s,∀k≤N,coeff R k (read j f a)=coeff R k (read j g a))
    (m : ℕ) (h : m+j s≤N) : coeff R m (f s)=coeff R m (g s) := by
  have q := topMatch s (fun b=>coeff R (m+j s) (X^(j b)*f b))
    (fun b=>coeff R (m+j s) (X^(j b)*g b))
  have e := q (fun a ha=>by simpa only [read,map_sum] using p a ha _ h)
  rw [coeff_X_pow_mul,coeff_X_pow_mul] at e
  exact e

#print axioms topMatch
#print axioms readCoeff
end Port219
