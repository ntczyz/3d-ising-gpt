import Corner156Fold
import Bridge156Read
open Finset Tile148 Pauli149 Mirror150 Bridge155 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Corner156
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "U" => Config I

theorem halves (b : U) (i : I) (hi : b i=true) (f : U → ℝ) :
    ∑ x,f x = ∑ x ∈ univ.filter (fun x : U => x i=false), (f x+f (Tile148.flip b x)) := by
  have e : (∑ x ∈ univ.filter (fun x : U => x i=false),f (Tile148.flip b x)) =
      ∑ x ∈ univ.filter (fun x : U => x i=true),f x := by
    rw [sum_filter,sum_filter,←Equiv.sum_comp
      (Equiv.ofBijective _ (show Function.Involutive (Tile148.flip b) from flip_twice b).bijective)
      (fun x => if x i=true then f x else 0)]
    apply sum_congr rfl
    intro x _
    change _ = if Tile148.flip b x i=true then f (Tile148.flip b x) else 0
    simp [Tile148.flip,hi]
  rw [sum_add_distrib,e,sum_filter,sum_filter,←sum_add_distrib]
  exact sum_congr rfl (fun x _ => by cases x i <;> simp)

theorem all_centers {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I×I))
    (b : U) (hb : ∀ e∈F,b e.1≠b e.2) (i : I) (hi : b i=true) (n k : ℕ) :
    (∑ c, Matrix.trace (massMatrix t F c n ^ k)) =
    ∑ c ∈ univ.filter (fun x : U => x i=false),
      Matrix.trace (recur (fold (massMatrix t F c n) (factor t F n)) (factor t F n) k) := by
  rw [halves b i hi]
  exact sum_congr rfl (fun c _ =>
    (pair_traces b (mass_positive ht lt F n).ne' (mass_cross t F b hb c n) k).symm)

theorem folded_partition {K : ℝ} (hk : 0<K) (F : Finset (I×I)) (b : U)
    (hb : ∀ e∈F,b e.1≠b e.2) (i : I) (hi : b i=true) (n : ℕ) :
    (∑ p : Bridge156.Field U n,
      Bridge156.lattice (Bridge156.within K F) (Bridge156.across K) p) =
    Bridge156.factor K F n * ∑ c ∈ univ.filter (fun x : U => x i=false),
      Matrix.trace (fold (massMatrix (Real.tanh K) F c n) (factor (Real.tanh K) F n)) := by
  rw [Bridge156.partition]
  congr 1
  have ht : 0 < Real.tanh K := by
    rw [Real.tanh_eq_sinh_div_cosh]
    apply div_pos _ (Real.cosh_pos K)
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)
  have lt : Real.tanh K<1 := by
    rw [Real.tanh_eq_sinh_div_cosh,div_lt_iff (Real.cosh_pos K),one_mul,
      Real.sinh_eq,Real.cosh_eq]
    linarith only [Real.exp_pos (-K)]
  simpa only [pow_one,recur,massMatrix,Matrix.trace_smul,smul_eq_mul,Bridge156.mass]
    using all_centers ht lt F b hb i hi n 1

#print axioms halves
#print axioms all_centers
#print axioms folded_partition
end Corner156
