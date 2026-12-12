import OrbitGap149
import Mirror149Symm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A folded positive expansion of the rank-one transfer limit.
    Entrywise convergence of the ordinary matrix powers is the spectral input. -/
noncomputable section
open Filter Finset Tile148 Pauli149
open scoped BigOperators Matrix Topology
namespace OrbitInsert149
variable {I : Type*} [Fintype I] [DecidableEq I]

def size (I : Type*) [Fintype I] [DecidableEq I] : ℝ := Fintype.card (Config I)
theorem size_pos : 0 < size I := by
  letI : Nonempty (Config I) := ⟨plus⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

def amplitude (X : Mat I) (u : Label I) : ℝ := Matrix.trace (Z u * X)
def EvenLimit (M X : Mat I) := ∀ i j,
    Tendsto (fun n : ℕ => (M^(n+n)) i j) atTop (𝓝 (X i j))
def PositiveExpansion (X : Mat I) :=
    (∀ u, 0 ≤ amplitude X u) ∧ X = ∑ u, (amplitude X u / size I) • Z u

theorem symm_powers (L : K2 I) (symm : Lᵀ=L) (m : ℕ) (u v : Label I) :
    (L^m) u v=(L^m) v u := by
  have h : (L^m)ᵀ=L^m := by rw [Matrix.transpose_pow,symm]
  exact congrArg (fun X : K2 I => X v u) h

theorem read_amplitude {M : Mat I} {L : K2 I} (h : Mirror149.acts M M L)
    (m : ℕ) (u : Label I) :
    amplitude (M^(m+m)) u = size I * (L^m) u zeroWord := by
  have e : M^m * Z u * M^m = ∑ y, (L^m) u y • Z y := Mirror149.powers h m _
  have k : Matrix.trace (M^m * Z u * M^m) = amplitude (M^(m+m)) u := by
    rw [mul_assoc,Matrix.trace_mul_comm (M^m),amplitude,pow_add,mul_assoc]
  rw [←k,e,Matrix.trace_sum]
  simp [Matrix.trace_smul,trace_word,mul_ite,mul_comm,size]

theorem expand_even {M : Mat I} {L : K2 I} (h : Mirror149.acts M M L)
    (symm : Lᵀ=L) (nn : ∀ m : ℕ, ∀ i j, 0 ≤ (L^m) i j) (m : ℕ) :
    PositiveExpansion (M^(m+m)) := by
  constructor
  · intro u
    rw [read_amplitude h]
    exact mul_nonneg size_pos.le (nn _ _ _)
  · have e : M^m * Z zeroWord * M^m = ∑ y, (L^m) zeroWord y • Z y :=
      Mirror149.powers h m _
    rw [neutral,mul_one,←pow_add] at e
    refine e.trans (sum_congr rfl ?_)
    intro u _
    rw [read_amplitude h,symm_powers L symm m zeroWord u,mul_div_cancel_left₀ _ size_pos.ne']

theorem amplitude_limit {M X : Mat I} (h : EvenLimit M X) (u : Label I) :
    Tendsto (fun m : ℕ => amplitude (M^(m+m)) u) atTop (𝓝 (amplitude X u)) := by
  simp only [amplitude,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    (h j i).const_mul _

theorem pass_limit {M X : Mat I} (l : EvenLimit M X)
    (h : ∀ m : ℕ, PositiveExpansion (M^(m+m))) : PositiveExpansion X := by
  constructor
  · intro u
    exact ge_of_tendsto' (amplitude_limit l u) fun m => (h m).1 u
  · ext i j
    apply tendsto_nhds_unique (l i j)
    have eq : (fun n : ℕ => (M^(n+n)) i j) =
        fun n => ∑ u, amplitude (M^(n+n)) u / size I * Z u i j := by
      funext n
      exact (congrArg (fun W : Mat I => W i j) (h n).2).trans (by
        simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul])
    rw [eq]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact tendsto_finset_sum _ fun u _ => ((amplitude_limit l u).div_const _).mul_const _

theorem physical_expansion (t q s : ℝ) (ht : 0≤t) (lt : t≤1) (hq : 1≤q)
    (E : Finset (I × I)) (X : Mat I) (lim : EvenLimit (s • Mirror149.normT t q E) X) :
    PositiveExpansion X := by
  have a := Mirror149.scale_acts (Mirror149.normalized t q (by linarith) E) s s
  have symm : ((s*s) • Mirror149.P t q E)ᵀ = (s*s) • Mirror149.P t q E := by
    rw [Matrix.transpose_smul,Mirror149.symmetric]
  apply pass_limit lim
  refine expand_even a symm ?_
  intro m i j
  rw [smul_pow,Matrix.smul_apply,smul_eq_mul]
  exact mul_nonneg (pow_nonneg (mul_self_nonneg s) _)
    ((Mirror149.all_steps (Mirror149.process t q ht lt hq E) m).1 _ _)

#print axioms read_amplitude
#print axioms expand_even
#print axioms pass_limit
#print axioms physical_expansion
end OrbitInsert149

