import IsingPair150

/-! A computable positive expression: the numerator selects paths, the denominator
    is one unmarked return. Neither one uses a principal eigenvector. -/
open Finset Filter Pauli149 Tile148
open scoped Matrix BigOperators Topology
noncomputable section
namespace OrbitInsert149
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {M X : Mat I} {L : K2 I}

def combined (L : K2 I) (a b : List I) (n d : ℕ) :=
    select L a b n d n / (L^(n+d+n)) zeroWord zeroWord

theorem one_end (h : Mirror149.acts M M L) (lim : EvenLimit M X)
    (x : Label I) : Tendsto (fun n : ℕ => (L^n) x zeroWord) atTop
      (𝓝 (amplitude X x / size I)) := by
  have a := (amplitude_limit lim x).div_const (size I)
  simpa only [read_amplitude h,mul_div_cancel_left₀ _ size_pos.ne'] using a

theorem both_ends (h : Mirror149.acts M M L) (symm : Lᵀ=L) (lim : EvenLimit M X)
    (a b : List I) (d : ℕ) :
    Tendsto (fun n : ℕ => select L a b n d n) atTop (𝓝 (connectedSum L X a b d / size I)) := by
  simp only [connectedSum,select,sum_div]
  apply tendsto_finset_sum
  intro x _
  have left : Tendsto (fun n : ℕ => (L^n) zeroWord x) atTop (𝓝 (amplitude X x / size I)) := by
    simpa only [symm_powers L symm _ zeroWord x] using one_end h lim x
  rw [mul_div_assoc]
  apply left.mul
  rw [mul_div_assoc,sum_div]
  apply Tendsto.const_mul
  apply tendsto_finset_sum
  intro y _
  rw [mul_div_assoc]
  exact (one_end h lim _).const_mul _

theorem unmarked_limit (h : Mirror149.acts M M L) (lim : EvenLimit M X)
    (norm : Matrix.trace X=1) (d : ℕ) :
    Tendsto (fun n : ℕ => (L^(n+d+n)) zeroWord zeroWord) atTop (𝓝 (1 / size I)) := by
  have k : Tendsto (fun n : ℕ => n+d+n) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n => n) _ tendsto_id
    intro n
    dsimp only
    omega
  have b := (one_end h lim zeroWord).comp k
  simpa only [Function.comp_def,amplitude,neutral,one_mul,norm] using b

theorem ratio_limit (h : Mirror149.acts M M L) (symm : Lᵀ=L) (lim : EvenLimit M X)
    (norm : Matrix.trace X=1) (a b : List I) (d : ℕ) :
    Tendsto (fun n : ℕ => combined L a b n d) atTop (𝓝 (connectedSum L X a b d)) := by
  have v := (both_ends h symm lim a b d).div
    (unmarked_limit h lim norm d) (one_div_ne_zero (size_pos (I:=I)).ne')
  have k : connectedSum L X a b d / size I / (1 / size I) = connectedSum L X a b d := by
    field_simp [(size_pos (I:=I)).ne']
  rw [k] at v
  exact v

theorem scale_select (c : ℝ) (L : K2 I) (a b : List I) (n d : ℕ) :
    select (c • L) a b n d n = c^(n+d+n) * select L a b n d n := by
  simp only [select,smul_pow,Matrix.smul_apply,smul_eq_mul,mul_sum,pow_add]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem rescale (c : ℝ) (hc : c≠0) (L : K2 I) (a b : List I) (n d : ℕ) :
    combined (c • L) a b n d = combined L a b n d := by
  rw [combined,scale_select,smul_pow,Matrix.smul_apply,smul_eq_mul,
      mul_div_mul_left _ _ (pow_ne_zero _ hc),combined]

#print axioms ratio_limit
#print axioms rescale
end OrbitInsert149

