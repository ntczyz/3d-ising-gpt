import AxialPSD105
namespace RationalDistance105
open BigOperators FreeState105
noncomputable section
variable {F : Type*} [Field F]

/-- Coefficient of X^n in a polynomial times a formal coefficient sequence. -/
def coefficient (Q : Polynomial F) (a : ℕ → F) (n : ℕ) :=
  ∑ j∈Finset.range (n+1), Q.coeff j*a (n-j)

theorem split (Q : Polynomial F) (a : ℕ → F) {d : ℕ} (deg : Q.natDegree≤d) (n : ℕ) :
    coefficient Q a (n+d)=Q.coeff 0*a (n+d)+∑ i : Fin d,Q.coeff (d-i.val)*a (n+i.val) := by
  unfold coefficient
  rw [← Finset.sum_subset (Finset.range_mono (show d+1≤n+d+1 by omega)) (fun j _ hj => by
    have lt : Q.natDegree<j := by simp at hj; omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt lt]),Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  rw [add_comm]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => Q.coeff (d-i)*a (n+i))]
  rw [←Finset.sum_range_reflect (fun j => Q.coeff (j+1)*a (n+d-(j+1))) d]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [show d-1-i+1=d-i by omega,show n+d-(d-i)=n+i by omega]

theorem recurrence (P Q : Polynomial F) (a : ℕ → F) (d : ℕ)
    (degree : Q.natDegree≤d) (q0 : Q.coeff 0≠0)
    (represent : ∀ n,coefficient Q a n=P.coeff n) :
    ∃ c : Fin d → F,∀ n,P.natDegree+1≤n → a (n+d)=∑ i,c i*a (n+i.val) := by
  refine ⟨fun i => -(Q.coeff (d-i.val))/(Q.coeff 0),fun n hn => ?_⟩
  have h := represent (n+d)
  rw [split Q a degree,Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree<n+d by omega)] at h
  have eq : Q.coeff 0*a (n+d) = -(∑ i : Fin d,Q.coeff (d-i.val)*a (n+i.val)) := eq_neg_of_add_eq_zero_left h
  apply mul_left_cancel₀ q0
  rw [eq,Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp
  ring

theorem exclude (m : ℕ) : ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε →
    ∀ (F : Type*) [Field F] [Algebra ℝ F],¬∃ P Q : Polynomial F,
      Q.natDegree≤m+1 ∧ Q.coeff 0≠0 ∧ ∀ n,coefficient Q (fun i => algebraMap ℝ F (correlation K i)) n=P.coeff n := by
  obtain ⟨ε,hε,obs⟩ := AxialPSD105.over_fields m
  refine ⟨ε,hε,fun K hk he F _ _ h => ?_⟩
  obtain ⟨P,Q,hd,hq,h⟩ := h
  obtain ⟨c,rec⟩ := recurrence P Q _ _ hd hq h
  exact obs K hk he F ⟨P.natDegree+1,c,rec⟩

end
end RationalDistance105
#print axioms RationalDistance105.exclude

