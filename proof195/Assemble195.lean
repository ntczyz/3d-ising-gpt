import Clean195
/-! Turn the cleared polynomial operator into the tag format of Apply194.
The leading coefficient of any one nonzero block supplies a surviving tag. -/
namespace Assemble195
open Finset PowerSeries Quotient194 Floor194 Apply194 Euler195 Sweep195 Clean195
open scoped BigOperators Classical
noncomputable section
variable {B A : Type*} [CommRing B] [Field A]
def entry (P : Pair → Polynomial B) (d : ℕ) (z : Tag (Fin (d+1))) :=
  (P z.2).coeff z.1.val

def tags (E : Finset Pair) (P : Pair → Polynomial B) (d : ℕ) :=
  ((univ : Finset (Fin (d+1))) ×ˢ E).filter (fun z => entry P d z≠0)

theorem visible (E : Finset Pair) (P : Pair → Polynomial B) (d : ℕ)
    (h : ∀ q∈E,(P q).natDegree≤d) (nontriv : ∃ q∈E,P q≠0) :
    (tags E P d).Nonempty := by
  obtain ⟨q,hq,hne⟩ := nontriv
  let i : Fin (d+1) := ⟨(P q).natDegree,Nat.lt_succ_of_le (h q hq)⟩
  refine ⟨(i,q),Finset.mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hq⟩,?_⟩⟩
  change (P q).coeff (P q).natDegree ≠ 0
  rw [Polynomial.coeff_natDegree,Polynomial.leadingCoeff_ne_zero]
  exact hne

variable (e : PowerSeries B →+* A)
theorem one_row (E : Finset Pair) (P : Pair → Polynomial B) (d : ℕ) (i : Fin (d+1)) :
    raw e (tags E P d) (entry P d) i =
      ∑ q ∈ E, wt e q*C A (base e ((P q).coeff i.val)) := by
  rw [raw,tags,sum_filter,sum_product,sum_eq_single_of_mem i (mem_univ i)]
  · apply sum_congr rfl
    intro q _
    by_cases hn : (P q).coeff i.val=0
    · simp [entry,hn]
    · simp only [entry,hn,ne_eq,not_false_eq_true,if_true,wt,base,RingHom.comp_apply,map_mul]
      ring
  · intro j _ hji
    simp [hji]

theorem assemble (E : Finset Pair) (P : Pair → Polynomial B) (d : ℕ)
    (h : ∀ q∈E,(P q).natDegree≤d) (f : PowerSeries A) :
    operate e E P f=∑ i,raw e (tags E P d) (entry P d) i*iter X f i.val := by
  simp only [one_row,sum_mul,mul_assoc]
  rw [Finset.sum_comm,operate]
  apply sum_congr rfl
  intro q hq
  rw [promote (base e) (P q) d (h q hq),Finset.mul_sum]

#print axioms visible
#print axioms one_row
#print axioms assemble
end
end Assemble195
