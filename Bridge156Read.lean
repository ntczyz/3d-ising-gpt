import Bridge156Trace
import Bridge156Scale
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156 Real
open scoped BigOperators Matrix
noncomputable section
namespace Bridge156
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

theorem group_fixed (D : X → ℝ) (V : X → X → ℝ) (n : ℕ) (f : X → ℝ) :
    (∑ p : Field X n, f (p none none) * lattice D V p) = ∑ c, f c * fixed D V c n := by
  simp only [fixed,mul_sum]
  rw [sum_comm (f:=fun c p => f c * (if p none none=c then lattice D V p else 0))]
  apply sum_congr rfl
  intro p _
  simp

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "U" => Config I

def mass (t : ℝ) (F : Finset (I×I)) (n : ℕ) (c : U) :=
  plane t F c * Matrix.trace ((dressed t F c n)^4)

theorem physical_K (K : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) :
    fixed (within K F) (across K) c n = factor K F n * mass (tanh K) F n c := by
  rw [mass,←physical,fixed,fixed,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [lattice_K]
  split <;> simp

theorem unnormalized (K : ℝ) (F : Finset (I×I)) (n : ℕ) (f : U → ℝ) :
    (∑ p : Field U n, f (p none none) * lattice (within K F) (across K) p) =
      factor K F n * ∑ c, f c * mass (tanh K) F n c := by
  rw [group_fixed,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [physical_K,mul_left_comm]

theorem partition (K : ℝ) (F : Finset (I×I)) (n : ℕ) :
    (∑ p : Field U n, lattice (within K F) (across K) p) =
      factor K F n * ∑ c, mass (tanh K) F n c := by
  simpa only [one_mul] using unnormalized K F n (fun _ => 1)

theorem factor_pos (K : ℝ) (F : Finset (I×I)) (n : ℕ) : 0 < factor K F n := by
  have := cosh_pos K
  unfold factor
  positivity

theorem lattice_pos (K : ℝ) (F : Finset (I×I)) (p : Field U n) :
    0 < lattice (within K F) (across K) p := by
  have hi : ∀ (q : Axis n → U) (i : Axis n), 0 < incoming (across K) q i := by
    intro q i
    rcases i with _|⟨s,i⟩
    · exact zero_lt_one
    exact prod_pos fun _ _ => exp_pos _
  exact prod_pos fun i _ => prod_pos fun j _ =>
    mul_pos (mul_pos (prod_pos fun _ _ => exp_pos _) (hi _ _)) (hi _ _)

theorem mass_pos (K : ℝ) (F : Finset (I×I)) (n : ℕ) (c : U) :
    0 < mass (tanh K) F n c := by
  have pos : 0 < fixed (within K F) (across K) c n := by
    apply sum_pos'
    · intro p _
      split
      · exact (lattice_pos K F p).le
      · exact le_refl _
    · refine ⟨fun _ _ => c,mem_univ _,?_⟩
      rw [if_pos rfl]
      exact lattice_pos K F _
  rw [physical_K] at pos
  exact pos_of_mul_pos_right pos (factor_pos K F n).le

theorem total_pos (K : ℝ) (F : Finset (I×I)) (n : ℕ) :
    0 < ∑ c, mass (tanh K) F n c := by
  exact sum_pos (fun c _ => mass_pos K F n c) univ_nonempty

theorem read_center (K : ℝ) (F : Finset (I×I)) (n : ℕ) (f : U → ℝ) :
    (∑ p : Field U n, f (p none none) * lattice (within K F) (across K) p) /
       (∑ p : Field U n, lattice (within K F) (across K) p) =
    (∑ c, f c * mass (tanh K) F n c) / (∑ c, mass (tanh K) F n c) := by
  rw [unnormalized,partition,mul_div_mul_left _ _ (factor_pos K F n).ne']

#print axioms physical_K
#print axioms partition
#print axioms total_pos
#print axioms read_center
end Bridge156
