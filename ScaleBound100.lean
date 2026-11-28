import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ScaleBound100
open BigOperators

-- Explicit constant 100 exp(100). The physical upper cutoff u≤1/32
-- is unnecessary for this scalar bound.
theorem exponential_error (h u : ℝ) (d : ℕ) (lo : 1≤h)
    (hi : h≤1+100*u^4) (scale : (d:ℝ)*u^4≤1) :
    0≤h^d-1 ∧ h^d-1 ≤ (100*Real.exp 100)*(d:ℝ)*u^4 := by
  have hpos : 0≤h := by linarith
  have eb : h≤Real.exp (100*u^4) := hi.trans (by
    simpa [add_comm] using Real.add_one_le_exp (100*u^4))
  have one_term (i : ℕ) (il : i≤d) : h^i≤Real.exp 100 := by
    have iri : (i:ℝ)≤(d:ℝ) := by exact_mod_cast il
    calc
      h^i ≤ (Real.exp (100*u^4))^i := pow_le_pow_left hpos eb i
      _ = Real.exp ((i:ℝ)*(100*u^4)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have er := mul_le_mul_of_nonneg_right iri (by positivity : 0≤u^4)
        linarith)
  have ub : (∑ i∈Finset.range d, h^i) ≤ (d:ℝ)*Real.exp 100 := by
    calc
      _ ≤ ∑ _i∈Finset.range d, Real.exp 100 := Finset.sum_le_sum
        fun i hi => one_term i (Nat.le_of_lt (Finset.mem_range.mp hi))
      _ = _ := by simp
  refine ⟨by linarith [one_le_pow_of_one_le lo d],?_⟩
  rw [←geom_sum_mul]
  calc
    _ ≤ ((d:ℝ)*Real.exp 100)*(100*u^4) :=
      mul_le_mul ub (by linarith) (by linarith) (by positivity)
    _ = _ := by ring

theorem ballistic_error (h u B : ℝ) (d : ℕ) (hu : 0≤u) (lo : 1≤h)
    (hi : h≤1+100*u^4) (scale : (d:ℝ)*u^4≤1) (ball : (d:ℝ)*u≤B) :
    h^d-1 ≤ (100*Real.exp 100)*B*u^3 := by
  have result := (exponential_error h u d lo hi scale).2
  have small := mul_le_mul_of_nonneg_right ball
    (by positivity : 0≤(100*Real.exp 100)*u^3)
  linarith only [small,result]

theorem bounded_du (h u B : ℝ) (d : ℕ) (hu : 0≤u) (lo : 1≤h)
    (hi : h≤1+100*u^4) (ball : (d:ℝ)*u≤B) (small : B*u^3≤1) :
    h^d-1 ≤ (100*Real.exp 100)*B*u^3 := by
  apply ballistic_error h u B d hu lo hi _ ball
  have x := mul_le_mul_of_nonneg_right ball (by positivity : 0≤u^3)
  linarith only [x,small]

open Filter Topology

theorem scaling_limit {I : Type*} (l : Filter I) (u h : I → ℝ) (d : I → ℕ)
    (B : ℝ) (limit : Tendsto u l (𝓝 0))
    (admissible : ∀ᶠ i in l, 0≤u i ∧ 1≤h i ∧ h i≤1+100*(u i)^4 ∧
      (d i:ℝ)*u i≤B) : Tendsto (fun i => (h i)^(d i)-1) l (𝓝 0) := by
  have lim3 : Tendsto (fun i => (u i)^3) l (𝓝 0) := by simpa using limit.pow 3
  have limB : Tendsto (fun i => B*(u i)^3) l (𝓝 0) := by
    simpa using lim3.const_mul B
  have major : Tendsto (fun i => (100*Real.exp 100)*B*(u i)^3) l (𝓝 0) := by
    simpa using lim3.const_mul ((100*Real.exp 100)*B)
  apply squeeze_zero' _ _ major
  · filter_upwards [admissible] with i a
    linarith [one_le_pow_of_one_le a.2.1 (d i)]
  · filter_upwards [admissible, limB.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with i a small
    exact bounded_du _ _ B _ a.1 a.2.1 a.2.2.1 a.2.2.2 small.le

end ScaleBound100
