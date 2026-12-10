import SideDefect136

namespace ContactGram137
open PowerSeries
open scoped BigOperators
noncomputable section
variable {R : Type*} [CommRing R]

theorem second_product (g h : PowerSeries R) :
    coeff R 2 (g*h) = coeff R 0 g*coeff R 2 h +
    coeff R 1 g*coeff R 1 h + coeff R 2 g*coeff R 0 h := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ,add_assoc]

/-- N is the conditional outer-plane partition function and Z its expectation
    on the center plane. F is their ratio; all three have unit constant term. -/
theorem normalized (Z F N : PowerSeries R) (A B a b : R)
    (h : Z*F=N) (z0 : coeff R 0 Z=1) (f0 : coeff R 0 F=1)
    (z1 : coeff R 1 Z=a) (z2 : coeff R 2 Z=b)
    (n1 : coeff R 1 N=A) (n2 : coeff R 2 N=B) :
    coeff R 1 F=A-a ∧ coeff R 2 F=(B-a*A)-(b-a^2) := by
  have h1 := congrArg (coeff R 1) h
  rw [SideDefect136.first_product,z0,f0,z1,n1,one_mul,mul_one] at h1
  have h2 := congrArg (coeff R 2) h
  rw [second_product,z0,f0,z1,z2,n2,one_mul,mul_one] at h2
  constructor
  · linear_combination h1
  · linear_combination h2-a*h1

/-- Nested power series use an independent variable for each of the two seams.
    Their normalized Gram kernel is identically 1 when either seam is cut. -/
theorem contact (Z L : PowerSeries (PowerSeries R))
    (deriv : Z*derivative (PowerSeries R) L=derivative (PowerSeries R) Z)
    (one : coeff (PowerSeries R) 0 Z=1)
    (cut : coeff R 0 (coeff (PowerSeries R) 1 Z)=0) :
    2*coeff R 2 (coeff (PowerSeries R) 2 L)=
      2*coeff R 2 (coeff (PowerSeries R) 2 Z)
      -(coeff R 1 (coeff (PowerSeries R) 1 Z))^2 := by
  have eqn := congrArg (coeff R 2) (SideDefect136.central_log Z L deriv one)
  simp only [two_mul,map_add,map_sub,pow_two,second_product,cut,zero_mul,mul_zero,
    zero_add,add_zero] at eqn ⊢
  exact eqn

/-- Finite Gibbs expectation of two normalized outer messages. -/
theorem gram_entry {I : Type*} [Fintype I] (μ : I → R) (F : I → PowerSeries R)
    (i j : ℕ) :
    coeff R i (coeff (PowerSeries R) j
      (∑ s, PowerSeries.mk (fun n => C R (μ s * coeff R n (F s))*F s))) =
    ∑ s, μ s * coeff R j (F s) * coeff R i (F s) := by
  simp only [map_sum, coeff_mk, coeff_C_mul]

#print axioms second_product
#print axioms normalized
#print axioms contact
#print axioms gram_entry
end
end ContactGram137
