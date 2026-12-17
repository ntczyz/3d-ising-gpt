import Edge213
import Carry213

namespace Sparse213
open Finset
variable {V : Type} [Fintype V] (s : Fin 3 → V ≃ V)

def mark (N : ℕ) (s : Fin 3 → V ≃ V) (D : V → Bool) := (3*N+1)*active D + total s D

theorem mark_ok (D : V → Bool) (N : ℕ) :
    mark N s D < (3*N+1)*(N+1) ↔ active D ≤ N :=
  degreeBound (Nat.le.intro (broken s D))

theorem mark_equal (D : V → Bool) {N k j : ℕ} (hk : k ≤ N) (hj : j ≤ 3*k) :
    mark N s D = (3*N+1)*k+j ↔ active D=k ∧ total s D=j := by
  constructor
  · intro e
    have h := (mark_ok s D N).mp (e ▸ (degreeBound hj).mpr hk)
    have d := broken s D
    exact injectMarks (by omega : total s D < 3*N+1) (by omega : j < 3*N+1) e
  · rintro ⟨h₁,h₂⟩
    rw [mark,h₁,h₂]

theorem factorMark {R : Type} [CommSemiring R] (D : V → Bool) (N : ℕ) (Q : R) :
    Q ^ mark N s D = (∏ x, Q ^ ((3*N+1)*(D x).toNat)) *
      ∏ i, ∏ x, Q ^ outBit (D x) (D (s i x)) := by
  simp_rw [prod_pow_eq_pow_sum, mark, total, outgoing, active, mul_sum, pow_add]

theorem markedEval {R : Type} [CommSemiring R] (D : V → Bool) (N : ℕ) (x : R) :
    x ^ mark N s D = (x^(3*N+1))^active D*x^total s D := by
  rw [mark,pow_add,pow_mul]

/-- A single nonnegative residue determines every activity and energy
    multiplicity simultaneously. Only the low-activity sector needs a size bound. -/
theorem oneTrace (U : Finset (V → Bool)) {Q N k j : ℕ}
    (hQ : (U.filter (fun D => active D ≤ N)).card < Q)
    (hk : k ≤ N) (hj : j ≤ 3*k) :
    (((∑ D ∈ U, Q^(mark N s D)) % Q^((3*N+1)*(N+1))) / Q^((3*N+1)*k+j)) % Q =
      (U.filter (fun D => active D=k ∧ total s D=j)).card := by
  have cap : ∀ a < (3*N+1)*(N+1), counts U (mark N s) a < Q := by
    intro a ha
    apply lt_of_le_of_lt _ hQ
    apply card_le_card
    intro D hD
    obtain ⟨hU,hact⟩ := mem_filter.mp hD
    exact mem_filter.mpr ⟨hU,(mark_ok s D N).mp (by rw [hact]; exact ha)⟩
  rw [recover U (mark N s) (by omega : 0 < Q) cap _ ((degreeBound hj).mpr hk), counts]
  congr 1
  ext D
  simp only [mem_filter,mark_equal s D hk hj]

#print axioms mark_ok
#print axioms mark_equal
#print axioms factorMark
#print axioms markedEval
#print axioms oneTrace
end Sparse213
