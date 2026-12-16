import Assemble195
/-! A homogeneous Euler equation for S on the chart gives a nonzero
homogeneous polynomial-coefficient Euler equation on the special fiber. -/
namespace Structure195
open Finset PowerSeries Quotient194 Floor194 Apply194 Sweep195 Clean195 Assemble195
open scoped BigOperators
noncomputable section
variable {B A : Type*} [CommRing B] [IsDomain B] [CharZero B] [Field A]

theorem structure_descent (e : PowerSeries B →+* A) (inj : Function.Injective e)
    (r : PowerSeries (PowerSeries B)) (S : PowerSeries A)
    (ps : (alpha e+map e r)*S=1)
    (E : Finset Pair) (P : Pair → Polynomial B) (d : ℕ)
    (bound : ∀ q∈E,(P q).natDegree≤d) (nz : ∃ q∈E,P q≠0)
    (srel : operate e E P S=0) :
    ∃ p : Fin ((E.image Prod.fst).card+d+1) → Polynomial B,
      (∃ i,p i≠0) ∧ ∑ i,(p i:PowerSeries B)*iter X (sp B r) i.val=0 := by
  classical
  let D := (E.image Prod.fst).card+d
  have lim : ∀ q∈E,(cleaned E P q).natDegree ≤ D :=
    fun q hq => (Sweep195.order E P q).trans (Nat.add_le_add_left (bound q hq) _)
  obtain ⟨z,hz,cnz⟩ := nz
  have live := visible E (cleaned E P) D lim ⟨z,hz,nonzero E P z cnz⟩
  apply Apply194.transfer e inj r S ps D (tags E (cleaned E P) D)
    (entry (cleaned E P) D) live (fun _ h => (Finset.mem_filter.mp h).2)
  rw [←assemble e E (cleaned E P) D lim]
  exact clean_operator e E P S srel

theorem obstruction (e : PowerSeries B →+* A) (inj : Function.Injective e)
    (r : PowerSeries (PowerSeries B)) (S : PowerSeries A)
    (ps : (alpha e+map e r)*S=1)
    (ind : ∀ (d : ℕ) (p : Fin (d+1) → Polynomial B), (∃ i,p i≠0) →
        ∑ i,(p i:PowerSeries B)*iter X (sp B r) i.val≠0)
    (E : Finset Pair) (P : Pair → Polynomial B) (nz : ∃ q∈E,P q≠0) :
    operate e E P S≠0 := by
  have nonempty : E.Nonempty := by
    obtain ⟨q,hq,_⟩ := nz
    exact ⟨q,hq⟩
  obtain ⟨w,_,maximal⟩ := exists_max_image E (fun z => (P z).natDegree) nonempty
  intro h
  obtain ⟨p,hp,equation⟩ :=
    structure_descent e inj r S ps E P (P w).natDegree maximal nz h
  exact ind _ p hp equation

#print axioms structure_descent
#print axioms obstruction
end
end Structure195
