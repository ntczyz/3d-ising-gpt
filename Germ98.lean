import Mathlib.LinearAlgebra.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Abel

namespace Germ98
open BigOperators
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

-- Original, unsplit order-m Cauchy coefficient of T(t)r(t)=λ(t)r(t).
def coeffEq (T : ℕ → V →ₗ[R] V) (r : ℕ → V) (a : ℕ → R) (m : ℕ) : Prop :=
  (∑ j ∈ Finset.range (m+1), T j (r (m-j))) =
    ∑ j ∈ Finset.range (m+1), a j • r (m-j)

-- Contributions at order n+1 that only use previously found coefficients.
def forcing (T : ℕ → V →ₗ[R] V) (r : ℕ → V) (n : ℕ) : V :=
  ∑ i ∈ Finset.range (n+1), T (i+1) (r (n-i))

def feedback (a : ℕ → R) (r : ℕ → V) (n : ℕ) : V :=
  ∑ i ∈ Finset.range n, a (i+1) • r (n-i)

theorem split_coeff (T : ℕ → V →ₗ[R] V) (r : ℕ → V) (a : ℕ → R)
    (n : ℕ) (unitCoeff : a 0=1) :
    coeffEq T r a (n+1) ↔
      T 0 (r (n+1)) + forcing T r n =
        r (n+1) + feedback a r n + a (n+1) • r 0 := by
  unfold coeffEq forcing feedback
  rw [Finset.sum_range_succ', Finset.sum_range_succ'
    (fun j => a j • r (n+1-j))]
  simp only [Nat.add_sub_add_right, Nat.sub_zero, unitCoeff, one_smul]
  rw [Finset.sum_range_succ (fun k => a (k+1) • r (n-k))]
  simp only [Nat.sub_self]
  simp only [add_assoc,add_comm,add_left_comm]

theorem feedback_zero (ell : V →ₗ[R] R) (a : ℕ → R) (r : ℕ → V)
    (n : ℕ) (prior : ∀ j, 0<j → j≤n → ell (r j)=0) :
    ell (feedback a r n)=0 := by
  unfold feedback
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [map_smul, prior (n-i) (by omega) (by omega), smul_zero]

-- Rank-one leading transfer P(v)=ell(v)e. In normalized coordinates the
-- next scalar and vector coefficients are uniquely determined, and
-- conversely the two updates solve the full Cauchy equation at that order.
theorem normalized_update_iff (ell : V →ₗ[R] R) (e : V) (he : ell e = 1)
    (T : ℕ → V →ₗ[R] V) (r : ℕ → V) (a : ℕ → R) (n : ℕ)
    (hT : ∀ v, T 0 v = ell v • e) (hr : r 0=e) (ha : a 0=1)
    (prior : ∀ j, 0<j → j≤n → ell (r j)=0) :
    (coeffEq T r a (n+1) ∧ ell (r (n+1))=0) ↔
      (a (n+1)=ell (forcing T r n) ∧
       r (n+1)=forcing T r n - ell (forcing T r n) • e - feedback a r n) := by
  have hb := feedback_zero ell a r n prior
  rw [split_coeff T r a n ha, hT, hr]
  constructor
  · rintro ⟨h,hv⟩
    simp only [hv,zero_smul,zero_add] at h
    have proj := congrArg ell h
    simp only [map_add,hv,hb,zero_add,map_smul,he,smul_eq_mul,mul_one] at proj
    refine ⟨proj.symm,?_⟩
    rw [proj,h]
    abel
  · rintro ⟨hl,hv⟩
    have zero : ell (r (n+1))=0 := by
      rw [hv]
      simp [map_sub,map_smul,he,hb]
    refine ⟨?_,zero⟩
    rw [zero,zero_smul,zero_add,hl,hv]
    abel

-- At zero coupling every physical Boltzmann entry equals one. Dividing by
-- the number of boundary configurations gives precisely the required P.
section PhysicalSeed
variable {S : Type*} [Fintype S] [Nonempty S]

def uniformMean (f : S → ℚ) : ℚ :=
  (∑ x, f x) / Fintype.card S

theorem constant_seed : uniformMean (fun _ : S => 1)=1 := by
  have nc : (Fintype.card S : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [uniformMean,nc]

theorem zero_coupling_transfer (f : S → ℚ) :
    (fun _ : S => ∑ y, ((Fintype.card S : ℚ)⁻¹ * f y)) =
      uniformMean f • (fun _ : S => (1:ℚ)) := by
  funext x
  simp [uniformMean, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  rw [Finset.sum_mul]

end PhysicalSeed

end Germ98
