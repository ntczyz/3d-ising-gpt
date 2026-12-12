import Tile148
open Tile148 Finset
open scoped BigOperators Matrix

namespace Fold149Rates
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def monomial (a : I → ℝ) (f : I → I) : Matrix I I ℝ :=
  Matrix.of fun i j => if j=f i then a i else 0

theorem signed_transpose (a : I → ℝ) (f : I → I)
    (hf : Function.Involutive f) (s : ℝ) (ha : ∀ i, a (f i)=s*a i) :
    (monomial a f)ᵀ = s • monomial a f := by
  ext i j
  simp only [Matrix.transpose_apply,monomial,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : j=f i
  · subst j
    rw [hf, if_pos rfl, if_pos rfl,ha]
  · have hx : i ≠ f j := fun q => h (by rw [q,hf])
    rw [if_neg h, if_neg hx,mul_zero]

theorem global_grade (a : I → ℝ) (f p : I → I) (hp : Function.Involutive p)
    (comm : ∀ i, f (p i)=p (f i)) (e : ℝ) (ha : ∀ i, a (p i)=e*a i) (i j : I) :
    monomial a f (p i) (p j) = e * monomial a f i j := by
  simp only [monomial,Matrix.of_apply,comm,hp.injective.eq_iff,ha]
  split <;> simp

theorem trace_extract (a : I → ℝ) (f : I → I) (W : Matrix I I ℝ) :
    Matrix.trace ((monomial a f)ᵀ * W) = ∑ i, a i * W i (f i) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp [monomial]

theorem signed_return (X : Matrix I I ℝ) (hs : Xᵀ=X) (a : I → ℝ) (f : I → I) :
    Matrix.trace ((monomial a f)ᵀ * (X * monomial a f * X)) =
    ∑ i, ∑ j, a i*a j * X i j * X (f i) (f j) := by
  rw [trace_extract]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc]
  simp only [Matrix.mul_apply,monomial,Matrix.of_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have he : X (f j) (f i)=X (f i) (f j) := by
    change Xᵀ (f i) (f j)=_
    rw [hs]
  simp [he]
  ring

theorem return_formula (T B U : Matrix I I ℝ) (c : ℝ)
    (ht : Tᵀ=T) (hu : Uᵀ*U=1) (hb : B*U=c • (U*Tᵀ))
    (a : I → ℝ) (f : I → I) (k : ℕ) :
    let O := U * monomial a f
    Matrix.trace (Oᵀ * (B^k * O * T^k)) =
      c^k * ∑ i, ∑ j, a i*a j * (T^k) i j * (T^k) (f i) (f j) := by
  dsimp
  have hs : (T^k)ᵀ=T^k := by rw [Matrix.transpose_pow,ht]
  rw [← signed_return (T^k) hs, Matrix.transpose_mul, ← mul_assoc (B^k),
      iterate hb,ht,Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,Matrix.trace_smul,
      smul_eq_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Uᵀ,hu,one_mul]

-- A positive coordinate permutation preserving the transfer leaves a nonzero
-- eigenvector with the same eigenvalue in its fixed subspace.
theorem positive_projection (A : Matrix I I ℝ) (p : I → I)
    (hp : Function.Involutive p) (hc : ∀ i j, A (p i) (p j)=A i j)
    (x : I → ℝ) (hpos : ∀ i, 0 ≤ x i) (hn : ∃ i, 0 < x i)
    (r : ℝ) (he : ∀ i, ∑ j, A i j*x j=r*x i) :
    ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧
      (∀ i, y (p i)=y i) ∧ (∀ i, ∑ j, A i j*y j=r*y i) := by
  refine ⟨fun i => x i+x (p i),fun i => add_nonneg (hpos _) (hpos _),?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := hn
    exact ⟨i,add_pos_of_pos_of_nonneg hi (hpos _)⟩
  · intro i
    dsimp only
    rw [hp,add_comm]
  · intro i
    have e : ∑ j, A i j*x (p j) = r*x (p i) := by
      rw [← he (p i)]
      exact Fintype.sum_equiv (Equiv.ofBijective p hp.bijective)
        (fun j => A i j*x (p j)) (fun j => A (p i) j*x j)
        (fun j => by change _ = A (p i) (p j)*x (p j); rw [hc])
    simp only [mul_add,Finset.sum_add_distrib,he,e]

#print axioms signed_transpose
#print axioms global_grade
#print axioms signed_return
#print axioms return_formula
#print axioms positive_projection
end
end Fold149Rates

