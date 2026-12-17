import Bounds214
import Circle214
namespace Boundary214
open Finset Filter Kernel202
open scoped Topology
noncomputable section

theorem limitU (U B : ℕ → ℝ) (f : falls U B) (h : ∀ n, 0≤B n ∧ B n≤3) :
    ∃ p,Tendsto U atTop (𝓝 p) := by
  have dec : Antitone (fun n => U (n+1)) := by
    apply antitone_nat_of_succ_le
    intro n
    have t := f (n+1) (by omega)
    have w : 0 ≤ rate ((↑(n+1:ℕ):ℝ)+1) := by
      rw [rate,Nat.cast_add,Nat.cast_one]
      exact div_nonneg (by norm_num) (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
    exact sub_nonneg.mp ((mul_nonneg (h (n+1+1)).1 w).trans t.ge)
  have b : BddBelow (Set.range (fun n => U (n+1))) := by
    refine ⟨U 1-3*mass 1,?_⟩
    rintro _ ⟨n,rfl⟩
    have k := endpoint U B f 1 n le_rfl
    rw [add_comm 1 n] at k
    have v : U 1 - U (n+1) ≤ 3*mass 1 := by
      rw [←k]
      calc
        _ ≤ ∑ i ∈ range n,3*rate (1+i+1:ℝ) := by
          apply sum_le_sum
          intro i _
          rw [loss,Nat.cast_one]
          exact mul_le_mul_of_nonneg_right (h _).2 (div_nonneg (by norm_num)
            (by nlinarith [Nat.cast_nonneg (α:=ℝ) i]))
        _ ≤ 3*mass 1 := by
          rw [←mul_sum,tail 1 le_rfl]
          linarith [(mass_bound (1+n) (by linarith [Nat.cast_nonneg (α:=ℝ) n])).1]
    change U 1-3*mass 1 ≤ U (n+1)
    linarith
  exact ⟨_,(tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf dec b)⟩

/-- Given just the positive-circle realisations of each finite list of coefficients,
a bound on the radial observable and its uniform one-sided limit, the two explicit
polynomials recover that limit and remove the leading error of the pressure.
Identifying p with the physical reduced pressure uses the argument of round 202. -/
theorem polynomial_solution {X : Type*} (u : X → ℕ → ℝ) (M : X → ℝ → ℝ) (m : X → ℝ)
    (roots : ∀ x,realises (u x) (M x)) (cap : ∀ x r,0<r → r<1 → M x r ≤1)
    (e : ∀ d : ℝ,0<d → ∃ a : ℝ,a<1 ∧ ∀ x r,a<r → r<1 → |M x r-m x| ≤ d) :
    ∃ p : X → ℝ, (∀ x, Tendsto (upper (u x)) atTop (𝓝 (p x))) ∧
    ∀ ε : ℝ,0<ε → ∀ᶠ N in atTop, ∀ x,
      |pressure (upper (u x) N) (upper (u x) (2*N)) (mass N) (mass (2*N))-p x| ≤ ε/N ∧
      |ordered (upper (u x) N) (upper (u x) (2*N)) (mass N) (mass (2*N))-m x| ≤ ε := by
  have t (x : X) := fromRoots _ _ (roots x)
  have b (x : X) := trivial_bound _ _ (roots x) (cap x)
  have l (x : X) := limitU _ _ (t x).2 (b x)
  refine ⟨fun x => (l x).choose,fun x => (l x).choose_spec,?_⟩
  exact through u (fun x => upper (u x)) (fun x => meanB (u x)) M m _
    (fun x => (t x).2) (fun x => (l x).choose_spec) b (fun x => (t x).1)
    (fun x => scaled (u x)) (fun x => magAbsolute _ _ (roots x)) e

#print axioms limitU
#print axioms polynomial_solution
end
end Boundary214
