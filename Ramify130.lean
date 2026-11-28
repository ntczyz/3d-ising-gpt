import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Eval

namespace Ramify130
open scoped BigOperators
open PowerSeries
noncomputable section

variable {F : Type*} [CommRing F] [IsDomain F]

/-- One row of a polynomial whose degree in the temperature variable is less than q. -/
def row {q : ℕ} (b : Fin q → F) : PowerSeries F :=
  ∑ i : Fin q, C F (b i) * X^i.val

theorem row_coeff {q : ℕ} (b : Fin q → F) (i : Fin q) :
    coeff F i.val (row b) = b i := by
  unfold row
  rw [map_sum,Finset.sum_eq_single i]
  · simp [coeff_C_mul,coeff_X_pow]
  · intro j _ ne
    have hn : i.val≠j.val := fun h => ne (Fin.ext h.symm)
    simp [coeff_C_mul,coeff_X_pow,hn]
  · simp

/-- A series starting at order q does not affect any lower coefficient after multiplication. -/
theorem low_product {q : ℕ} (D E : PowerSeries F)
    (hD : ∀ j<q,coeff F j D=0) (i : Fin q) : coeff F i.val (D*E)=0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have e := Finset.mem_antidiagonal.mp hj
  rw [hD j.1 (by omega),zero_mul]

/-- Ordinary evaluation of sum_j sum_i b(j,i) X^i D^j. -/
def value {q : ℕ} (D : PowerSeries F) (n : ℕ) (b : ℕ → Fin q → F) : PowerSeries F :=
  ∑ j∈Finset.range n,row (b j)*D^j

theorem value_succ {q : ℕ} (D : PowerSeries F) (n : ℕ) (b : ℕ → Fin q → F) :
    value D (n+1) b=row (b 0)+D*value D n (fun j => b (j+1)) := by
  unfold value
  rw [Finset.sum_range_succ',Finset.mul_sum,pow_zero,mul_one,add_comm]
  apply congrArg (row (b 0) + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

/-- Independence over a polynomial in the defect with arbitrary finite degree.
The bound q may be any guaranteed order of vanishing of the nonzero series D. -/
theorem independent {q : ℕ} (D : PowerSeries F) (dn : D≠0)
    (low : ∀ j<q,coeff F j D=0) (n : ℕ) (b : ℕ → Fin q → F)
    (relation : value D n b=0) : ∀ t<n,∀ i,b t i=0 := by
  induction n generalizing b with
  | zero => intro t ht; omega
  | succ n ih =>
    rw [value_succ] at relation
    have initial (i : Fin q) : b 0 i=0 := by
      have h := congrArg (coeff F i.val) relation
      simpa only [map_add,row_coeff,low_product D _ low,map_zero,add_zero] using h
    have r0 : row (b 0)=0 := by simp [row,initial]
    rw [r0,zero_add] at relation
    have further := ih (fun j => b (j+1)) ((mul_eq_zero.mp relation).resolve_left dn)
    intro t ht i
    cases t with
    | zero => exact initial i
    | succ j => exact further j (by omega) i

theorem order_six (D : PowerSeries F) (low : ∀ j<6,coeff F j D=0)
    (six : coeff F 6 D≠0) (n : ℕ) (b : ℕ → Fin 6 → F)
    (relation : value D n b=0) : ∀ t<n,∀ i,b t i=0 := by
  have dn : D≠0 := fun h => six (by rw [h,map_zero])
  exact independent D dn low n b relation

/-- The polynomials in the correlation coordinate may have unrelated and arbitrarily large degrees. -/
theorem polynomial_independent {q : ℕ} (D : PowerSeries F) (dn : D≠0)
    (low : ∀ j<q,coeff F j D=0) (B : Fin q → Polynomial F)
    (relation : (∑ i : Fin q, X^i.val*(B i).eval₂ (C F) D)=0) : ∀ i,B i=0 := by
  let n := (∑ i : Fin q,(B i).natDegree)+1
  have bound (i : Fin q) : (B i).natDegree<n := Nat.lt_succ_of_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (B j).natDegree) (Finset.mem_univ i))
  let b := fun (j : ℕ) (i : Fin q) => (B i).coeff j
  have expansion : value D n b = ∑ i : Fin q, X^i.val*(B i).eval₂ (C F) D := by
    unfold value row
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval₂_eq_sum_range' (C F) (bound i),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [b]
    ring
  have each := independent D dn low n b (expansion.trans relation)
  intro i
  ext j
  by_cases h : j<n
  · exact (each _ h i).trans (Polynomial.coeff_zero _).symm
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (bound i) (Nat.le_of_not_lt h)),
      Polynomial.coeff_zero]

/-- The same exclusion in the physical coordinate Ccorr=1−D, by the polynomial involution Y↦1−Y. -/
theorem correlation_independent {q : ℕ} (D : PowerSeries F) (dn : D≠0)
    (low : ∀ j<q,coeff F j D=0) (B : Fin q → Polynomial F)
    (relation : (∑ i : Fin q, X^i.val*(B i).eval₂ (C F) (1-D))=0) : ∀ i,B i=0 := by
  let shift : Polynomial F := 1-Polynomial.X
  have h : (∑ i : Fin q,X^i.val*((B i).comp shift).eval₂ (C F) D)=0 := by
    simpa only [Polynomial.eval₂_comp,shift,Polynomial.eval₂_sub,Polynomial.eval₂_one,
      Polynomial.eval₂_X] using relation
  have he := polynomial_independent D dn low (fun i => (B i).comp shift) h
  intro i
  have back := congrArg (fun p : Polynomial F => p.comp shift) (he i)
  simpa [Polynomial.comp_assoc,shift,Polynomial.sub_comp] using back

end
end Ramify130
