import Jet204

namespace Rim204
open Finset
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] [CharZero F] {B : ℕ → F} {n : ℕ}

/-- Absence of linear forward recurrences with polynomial coefficients,
    even for recurrences with arbitrarily large finite shifts. -/
def NoRec (B : ℕ → F) : Prop :=
  ∀ D : ℕ, ∀ P : ℕ → Polynomial F,
    (∀ k : ℕ, ∑ j ∈ range (D+1), (P j).eval (k:F) * B (k+j) = 0) →
    ∀ j ≤ D, P j = 0

def packed (v : Fin n → F) : Polynomial F :=
  ∑ i, Polynomial.monomial i.val (v i)

lemma packed_eval (v : Fin n → F) (z : F) :
    (packed v).eval z = ∑ i, z^i.val * v i := by
  simp only [packed,Polynomial.eval_finset_sum,Polynomial.eval_monomial,mul_comm]

lemma packed_coeff (v : Fin n → F) (i : Fin n) :
    (packed v).coeff i.val = v i := by
  rw [packed,Polynomial.finset_sum_coeff,sum_eq_single_of_mem i (mem_univ i)]
  · simp [Polynomial.coeff_monomial]
  · intro j _ ne
    exact (Polynomial.coeff_monomial).trans (if_neg (mt Fin.ext ne))

/-- No real ordering or positivity of the relation coefficients is needed. -/
theorem separate (c : Fin n → F) (L : ℕ)
    (h : ∀ r : ℕ, L ≤ r → ∑ i, (2*(r:F))^i.val * c i = 0) :
    ∀ i, c i = 0 := by
  let a := fun s : ℕ => 2*((L+s:ℕ):F)
  have inj : Function.Injective a := by
    intro x y eq
    dsimp only [a] at eq
    have g := mul_left_cancel₀ (by norm_num : (2:F) ≠ 0) eq
    exact Nat.add_left_cancel (Nat.cast_injective g)
  have zero : packed c = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨s,rfl⟩
    change (packed c).eval (a s) = 0
    rw [packed_eval]
    exact h (L+s) (by omega)
  intro i
  rw [← packed_coeff c i,zero,Polynomial.coeff_zero]

theorem nonrecurrence (h : NoRec B) (A : Fin n → Polynomial F)
    (hA : ∃ i, A i ≠ 0) (D : ℕ) (hD : ∀ i, (A i).natDegree ≤ D) :
    ∃ k, ∑ i, scan B (A i) i.val k D ≠ 0 := by
  by_contra! kill
  let row := fun j i => (A i).coeff j
  let P := fun j => (packed (row j)).comp
    (Polynomial.C (-4) * (Polynomial.X + Polynomial.C (j:F)))
  have formula (j : ℕ) (x : F) :
      (P j).eval x = ∑ i, (-4*(x+(j:F)))^i.val * (A i).coeff j := by
    simp only [P,row,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_C,packed_eval]
  have vanish : ∀ j ≤ D, P j = 0 := by
    apply h D
    intro k
    refine Eq.trans ?_ (kill k)
    simp only [scan,formula,Nat.cast_add,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  obtain ⟨i,hi⟩ := hA
  apply hi
  ext j
  rw [Polynomial.coeff_zero]
  by_cases le : j ≤ D
  · have z := separate (row j) 0 (by
      intro r _
      have ev := formula j (2*(r:F) / (-4) - (j:F))
      rw [vanish j le,Polynomial.eval_zero,sub_add_cancel,
        mul_div_cancel₀ _ (by norm_num : (-4:F) ≠ 0)] at ev
      exact ev.symm)
    exact z i
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hD i) (by omega))

#print axioms packed_eval
#print axioms packed_coeff
#print axioms separate
#print axioms nonrecurrence
end
end Rim204
