import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace PartitionScale22
-- Each flipped four-edge face changes edge count by at most four.
theorem flipWeight (t : ℝ) (ht : 0≤t) (h1 : t≤1)
    (old newCount : ℕ) (h : newCount≤old+4) :
    t^4*t^old ≤ t^newCount := by
  rw [mul_comm, ← pow_add]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [hk,pow_add]
  exact mul_le_of_le_one_right (pow_nonneg ht _) (pow_le_one _ ht h1)

-- The new independent plaquette doubles the old subspace by a disjoint coset.
theorem insert (t : ℝ) {I : Type*} [Fintype I] (a b : I→ℝ)
    (pairs : ∀ i, t^4*a i ≤ b i) :
    (1+t^4)*(∑ i,a i) ≤ (∑ i,a i)+(∑ i,b i) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pairs i)
  rw [← Finset.mul_sum] at h
  rw [add_mul,one_mul]
  exact add_le_add_left h _
theorem liftAll (v z : ℝ) (hv : 0≤v) (mass : ℕ→ℝ)
    (base : z=mass 0) (step : ∀ n,v*mass n ≤ mass (n+1)) (d : ℕ) :
    v^d*z ≤ mass d := by
  induction d with
  | zero => simp [base]
  | succ n ih =>
    rw [pow_succ, mul_comm (v^n),mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hv).trans (step n)

-- Empty-source coefficients dominate signed spin moments in each block.
theorem signedUpper {I : Type*} [Fintype I] (w a : I→ℝ)
    (hw : ∀ i,0≤w i) (ha : ∀ i,a i≤1) :
    (∑ i,w i*a i) ≤ ∑ i,w i :=
  Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) (ha i))
theorem cubeCount (n : ℤ) : 3*(n-1)*n^2-n^3+1=(n-1)^2*(2*n+1) := by ring
-- For a deck element with shift index b, nonzero
-- normal displacement costs at least twice its length in the cubic metric.
theorem glideLength (dx dy m b : ℤ) (hs : dx+dy=m*b) :
    2*|m*b| ≤ |dx|+|dy|+|-(m*b)| := by
  rw [abs_neg]
  have h := abs_add dx dy
  rw [hs] at h
  linarith
end PartitionScale22

