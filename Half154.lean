import Basis154
import Channel154Failure
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I] {H n : ℕ} {t : ℝ}

/-- For a stack of H+1 core rows, no homogeneous recurrence of order n ≤ H
    from fewer than half the row configurations is exact. Even the single
    test with a free end and n+1 true steps already fails. -/
theorem half_row (ht : 0<t) (lt : t<1) (E F : Finset (I×I))
    (depth : n≤H) {S : Finset (Config I)} (small : 2*S.card<2^Fintype.card I)
    (o : Config I) :
    let A := Channel154.attach t E (slab H F) (face H)
    let U := fun a k => Channel154.observed (Channel154.transfer (V t) A) a
      (fun _ => 1) k
    ¬∃ c : Config I → List (Config I) → ℝ,
      U o (n+1) = ∑ s ∈ S,∑ d ∈ range n,Channel154.poly A (c s) (d+1) *ᵥ U s (n-d) := by
  have e : 2*S.card<Fintype.card (Config I) := by
    simpa only [Config,Fintype.card_fun,Fintype.card_bool] using small
  exact Channel154.multi_failure e (vector_free ht lt E F (Nat.succ_le_succ depth)) o ht lt

theorem necessary (ht : 0<t) (lt : t<1) (E F : Finset (I×I)) (depth : n≤H)
    (S : Finset (Config I)) (o : Config I) (c : Config I → List (Config I) → ℝ) :
    let A := Channel154.attach t E (slab H F) (face H)
    let U := fun a k => Channel154.observed (Channel154.transfer (V t) A) a
      (fun _ => 1) k
    U o (n+1) = (∑ s ∈ S,∑ d ∈ range n,Channel154.poly A (c s) (d+1) *ᵥ U s (n-d)) →
      2^Fintype.card I ≤ 2*S.card := by
  intro A U eq
  exact le_of_not_gt fun small => half_row ht lt E F depth small o ⟨c,eq⟩

#print axioms half_row
#print axioms necessary
end Contact154
