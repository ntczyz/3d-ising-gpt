import Euler204
import Growth204

namespace Rim204
open Finset PowerSeries MovingPole148
open scoped BigOperators Classical
noncomputable section

def DiskBound (a : ℕ → ℕ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x < 1 → ∃ C : ℝ, ∀ N : ℕ,
    ∑ i ∈ range (N+1), (a i:ℝ)*x^i ≤ C

/-- General analytic input, stated as a hypothesis and NOT an axiom.
    Over ℂ it follows from Pólya–Carlson, the finite singularity property
    for D-finite series, and the coefficient bound for a rational series
    with no pole on the open unit disk. It mentions no Ising observable. -/
def IntegerGrowth (F : Type*) [Field F] : Prop :=
  ∀ a : ℕ → ℕ, DiskBound a → ¬NoRec (fun i => (a i:F)) →
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ N : ℕ,
      ∑ i ∈ range (N+1), (a i:ℝ) ≤ C*((N:ℝ)+1)^D

theorem disk : DiskBound deficit := by
  intro x hx hy
  exact ⟨_,fun N => partial_upper x hx hy N⟩

variable {F : Type*} [Field F] [CharZero F]

theorem nonrecursive (pc : IntegerGrowth F) : NoRec (fun i => (deficit i:F)) := by
  by_contra hrec
  obtain ⟨C,hC,D,slow⟩ := pc deficit disk hrec
  obtain ⟨N,hN⟩ := exceeds C hC D
  exact hN.not_le (slow N)

theorem first_deficit : deficit 1 = 6 := by
  have sq : ∃ j : ℕ, j^2=1 := ⟨1,by norm_num⟩
  have first (p : Counts) : coeff ℕ 1 (factor 1 * p) = coeff ℕ 1 p + coeff ℕ 0 p := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff ℕ i (factor 1) * coeff ℕ j p)]
    simp [sum_range_succ,factor]
  have init (p : Counts) : coeff ℕ 0 (factor 1 * p) = coeff ℕ 0 p :=
    factor_stable p (by decide)
  simp only [deficit,corners,addColors,first,init,theta,coeff_mk]
  norm_num [sq]

variable [TopologicalSpace F] [T2Space F] {f : Rows F}

/-- In addition to existence of the cubic limit, this statement requires
    the *planar* formula only in the range 0 ≤ k < r, and the generic
    analytic input above. There is no assumed recurrence obstruction for f. -/
theorem pressure_exclusion (h3 : LimitPressure f)
    (h2 : PlanarLimit (fun n => (deficit n:F))) (pc : IntegerGrowth F)
    (p : Temp186.Relation (Polynomial F) Grid)
    (hb : Temp186.bounded (gauge F) p) (live : ∃ w, ev w p ≠ 0) :
    ev (ordinary f) p ≠ 0 :=
  no_euler_relation h3 h2 (nonrecursive pc) p hb live

/-- At deficit one, the example operator in Li et al. B.3 leaves +72,
    independent of r. No analytic theorem on integer coefficients is needed. -/
theorem old_operator (h3 : LimitPressure f)
    (h2 : PlanarLimit (fun n => (deficit n:F))) (r : ℕ) (hr : 1 < r) :
    (coeff _ (2*r) (jet f 0 2 + jet f 0 1)).coeff (r^2-1) = (72:F) := by
  have h := limit_band h3 h2
  rw [map_add,Polynomial.coeff_add,rim_jet h 0 2 r 1 hr,rim_jet h 0 1 r 1 hr,
    first_deficit]
  norm_num

#print axioms disk
#print axioms nonrecursive
#print axioms first_deficit
#print axioms pressure_exclusion
#print axioms old_operator
end
end Rim204
