import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- A deterministic choice depends only on the histogram. In particular,
   ties have no multiplicity in the new outer sum. -/
namespace Sparse213
open Finset
noncomputable section
variable {I V : Type} [Fintype I] [Nonempty I]

def pick (c : I → ℕ) : I :=
  (univ.exists_min_image c univ_nonempty).choose

theorem selected (c : I → ℕ) (i : I) : c (pick c) ≤ c i :=
  (univ.exists_min_image c univ_nonempty).choose_spec.2 i (mem_univ i)

theorem light (c : I → ℕ) : Fintype.card I * c (pick c) ≤ ∑ i, c i := by
  simpa using sum_le_sum (s := (univ : Finset I)) (f := fun _ => c (pick c))
    (g := c) (fun i _ => selected c i)

variable [DecidableEq V] [DecidableEq I]

def load (m : V → I) (D : Finset V) (j : I) := (D.filter (fun x => m x = j)).card

theorem conservation (m : V → I) (D : Finset V) : ∑ i, load m D i = D.card := by
  simpa [load] using (sum_fiberwise D m (fun _ => (1 : ℕ)))

/-- Each direction may use a different eligible subset of the sites. -/
def seam (m : V → I) (E D : Finset V) :=
  (D ∩ E).filter (fun x => m x = pick (load m (D ∩ E)))

theorem light_seam (m : V → I) (E D : Finset V) :
    Fintype.card I * (seam m E D).card ≤ D.card := by
  have h := light (load m (D ∩ E))
  rw [conservation] at h
  exact h.trans (card_le_card (inter_subset_left D E))

def surface {d : ℕ} (m : Fin d → V → I) (E : Fin d → Finset V) (D : Finset V) :=
  univ.biUnion (fun i => seam (m i) (E i) D)

theorem bounded {d : ℕ} (m : Fin d → V → I) (E : Fin d → Finset V) (D : Finset V) :
    Fintype.card I * (surface m E D).card ≤ d * D.card := by
  unfold surface
  apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
  rw [mul_sum]
  simpa using sum_le_sum (s := (univ : Finset (Fin d)))
    (f := fun i => Fintype.card I * (seam (m i) (E i) D).card)
    (g := fun _ => D.card) (fun i _ => light_seam (m i) (E i) D)

/-- All assignments at a fixed truncation order can be processed in
    disjoint batches indexed by a chosen mark, even for signed weights. -/
theorem reindex {R A H : Type} [AddCommMonoid R] [DecidableEq H]
    (U : Finset A) (tag : A → H) (w : A → R) (T : Finset H)
    (cover : ∀ x ∈ U, tag x ∈ T) :
    (∑ x ∈ U, w x) = ∑ h ∈ T, ∑ x ∈ U.filter (fun x => tag x = h), w x :=
  (sum_fiberwise_of_maps_to cover w).symm

theorem sparse {R : Type} [AddCommMonoid R] {d N : ℕ}
    (m : Fin d → V → I) (E : Fin d → Finset V)
    (U : Finset (Finset V)) (w : Finset V → R)
    (hn : ∀ D ∈ U, D.card ≤ N) (S : Finset V) (all : ∀ D ∈ U, D ⊆ S) :
    (∑ D ∈ U, w D) =
    ∑ A ∈ S.powerset.filter (fun A => Fintype.card I * A.card ≤ d*N),
      ∑ D ∈ U.filter (fun D => surface m E D = A), w D := by
  apply reindex
  intro D hD
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(bounded m E D).trans
    (Nat.mul_le_mul_left d (hn D hD))⟩
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact all D hD (mem_inter.mp (mem_filter.mp hi).1).1

#print axioms selected
#print axioms light
#print axioms conservation
#print axioms light_seam
#print axioms bounded
#print axioms reindex
#print axioms sparse
end
end Sparse213
