import TraceLimit150
open Finset Filter Tile148 Pauli149 OrbitInsert149 IsingPair150
open scoped BigOperators Matrix Topology
noncomputable section
namespace Covariance150
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem cylinder_limit {t q α : ℝ} (ht : 0<t) (lt : t<1) (hq : 1≤q)
    {E : Finset (I × I)} {v : Config I → ℝ} (p : PositivePair t q E α v)
    (a b : List I) (d : ℕ) :
    Tendsto (fun n : ℕ => combined (Mirror149.P t q E) a b n d) atTop
      (𝓝 (cov (α⁻¹ • T t q E) (projector v) a b d)) := by
  have eq := (connected_ising t q α ht lt hq p.root E v p.positive p.unit p.eigen a b d).1
  have lim := (ordinary t q α ht lt hq p.root E v p.positive p.unit p.eigen).2
  let s := q^E.card/α
  have hp : 0<α := p.root
  have sp : 0<s := by dsimp [s]; positivity
  have sc : s • Mirror149.normT t q E=α⁻¹ • T t q E := by
    rw [Mirror149.normT,smul_smul]
    dsimp [s]
    congr 1
    field_simp
    ring
  rw [←sc] at lim
  have h := Mirror149.scale_acts (Mirror149.normalized t q (by linarith) E) s s
  have sy : ((s*s) • Mirror149.P t q E)ᵀ=(s*s) • Mirror149.P t q E := by
    rw [Matrix.transpose_smul,Mirror149.symmetric]
  have r := ratio_limit h sy lim p.unit a b d
  rw [eq]
  simpa only [rescale _ (mul_pos sp sp).ne'] using r

theorem positive_denominator (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (E : Finset (I × I)) (n : ℕ) :
    0 < (Mirror149.P t q E ^ n) zeroWord zeroWord := by
  have nn (x y : Config I) : 0 < Mirror149.normT t q E x y := by
    rw [Mirror149.normT,Matrix.smul_apply,smul_eq_mul]
    exact mul_pos (by positivity) (T_positive _ _ ht lt (by linarith) _ _ _)
  have g (m : ℕ) (x y : Config I) :
      0 ≤ (Mirror149.normT t q E ^ m) x y ∧ (x=y → 0 < (Mirror149.normT t q E ^ m) x y) := by
    induction m generalizing x y with
    | zero =>
      rw [pow_zero,Matrix.one_apply]
      by_cases h : x=y <;> simp [h]
    | succ m ih =>
      rw [pow_succ,Matrix.mul_apply]
      have k : 0 < ∑ z, (Mirror149.normT t q E ^ m) x z * Mirror149.normT t q E z y :=
        sum_pos' (fun z _ => mul_nonneg (ih _ _).1 (nn _ _).le)
          ⟨x,mem_univ _,mul_pos ((ih x x).2 rfl) (nn _ _)⟩
      exact ⟨k.le,fun _ => k⟩
  have l := read_amplitude (Mirror149.normalized t q (by linarith) E) n zeroWord
  rw [amplitude,neutral,one_mul] at l
  have t' : 0 < Matrix.trace (Mirror149.normT t q E ^ (n+n)) :=
    sum_pos' (fun x _ => (g _ x x).1) ⟨plus,mem_univ _,(g _ plus plus).2 rfl⟩
  rw [l] at t'
  exact pos_of_mul_pos_right t' size_pos.le

theorem no_input (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (E : Finset (I × I)) :
    ∃ α v, PositivePair t q E α v ∧
      (∀ β w, PositivePair t q E β w → α=β ∧ v=w) ∧
      ∀ (a b : List I) (d : ℕ),
        (∀ n, 0 < (Mirror149.P t q E ^ (n+d+n)) zeroWord zeroWord ∧
          0 ≤ select (Mirror149.P t q E) a b n d n) ∧
        Tendsto (fun n : ℕ => combined (Mirror149.P t q E) a b n d) atTop
          (𝓝 (cov (α⁻¹ • T t q E) (projector v) a b d)) := by
  obtain ⟨α,v,p,unique,_⟩ := all_moments _ _ ht lt hq E
  exact ⟨α,v,p,unique,fun a b d =>
    ⟨fun _ => ⟨positive_denominator t q ht lt hq E _,
      selected_nonneg (Mirror149.process _ _ ht.le lt.le hq E) _ _ _ _ _⟩,
      cylinder_limit ht lt hq p a b d⟩⟩
#print axioms cylinder_limit
#print axioms positive_denominator
#print axioms no_input
end Covariance150
