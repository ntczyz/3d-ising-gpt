import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive test vector that has a finite spectral resolution already detects
    the largest eigenvalue. The whole nonnegative kernel need not have a
    supplied spectral decomposition. No appeal to a Perron theorem. -/
noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace OrbitPeak149
variable {I : Type*} [Fintype I]
def act (P : I → I → ℝ) (f : I → ℝ) (i : I) := ∑ j, P i j * f j
def Mode (P : I → I → ℝ) (r : ℝ) (f : I → ℝ) := ∀ i, act P f i = r * f i
def Connected (P : I → I → ℝ) := ∀ A : I → Prop,
  (∀ i j, A i → 0 < P i j → A j) → ∀ i, A i → ∀ j, A j

variable {P : I → I → ℝ} {r s : ℝ} {u v : I → ℝ}
theorem spread (h : Connected P) (hp : ∀ i j, 0 ≤ P i j)
    (hu : Mode P r u) (hn : ∀ i, 0 ≤ u i) {i : I} (hi : u i = 0) :
    ∀ j, u j = 0 := by
  refine h (fun j => u j=0) ?_ i hi
  intro a b ha hab
  have eq : ∑ j, P a j * u j = 0 := (hu a).trans (by rw [ha,mul_zero])
  have hb := single_le_sum (s:=univ) (f:=fun j => P a j * u j)
     (fun j _ => mul_nonneg (hp a j) (hn j)) (mem_univ b)
  by_contra hn'
  exact (not_lt_of_ge (hb.trans eq.le)) (mul_pos hab (lt_of_le_of_ne (hn b) (Ne.symm hn')))

theorem dominate (hp : ∀ i j, 0 ≤ P i j) (hu : Mode P r u)
    (pos : ∀ i, 0 < u i) (hv : Mode P s v) (nz : ∃ i, 0 < v i) : s ≤ r := by
  obtain ⟨a,ha⟩ := nz
  obtain ⟨i,_,mx⟩ := exists_max_image univ (fun j => v j / u j) ⟨a,mem_univ _⟩
  have hi := lt_of_lt_of_le (div_pos ha (pos a)) (mx a (mem_univ a))
  have pi : 0 < v i := (div_pos_iff_of_pos_right (pos i)).mp hi
  apply le_of_mul_le_mul_right _ pi
  calc
    s * v i = act P v i := (hv i).symm
    _ ≤ act P u i * (v i/u i) := by
      unfold act
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [mul_assoc,mul_comm (u j)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff (pos j)).mp (mx j (mem_univ _))) (hp _ _)
    _ = r * v i := by rw [hu i]; field_simp [(pos i).ne']; ring

theorem simple (h : Connected P) (hp : ∀ i j, 0 ≤ P i j) (hu : Mode P r u)
    (pos : ∀ i, 0 < u i) (hv : Mode P r v) (a : I) :
    ∃ c : ℝ, ∀ i, v i=c*u i := by
  obtain ⟨i,_,mx⟩ := exists_max_image univ (fun j => v j / u j) ⟨a,mem_univ _⟩
  let c := v i/u i
  let w := fun j => c*u j-v j
  have hw : Mode P r w := by
    intro j
    have eq : act P w j = c*act P u j-act P v j := by
      simp only [act,w]
      simp only [mul_sub, sum_sub_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro k _
      ring
    rw [eq, hu j,hv j]
    simp only [w]
    ring
  have hn : ∀ j, 0 ≤ w j := fun j =>
    sub_nonneg.mpr ((div_le_iff (pos j)).mp (mx j (mem_univ _)))
  have hi : w i=0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (pos i).ne')
  exact ⟨c,fun j => (sub_eq_zero.mp (spread h hp hw hn hi j)).symm⟩

theorem leading_nonneg (hp : ∀ i j, 0 ≤ P i j)
    (S : Finset ℝ) (f : ℝ → I → ℝ)
    (hf : ∀ z ∈ S, Mode P z (f z)) (hz : ∀ z ∈ S, 0 < z)
    (test : ∀ i, 0 < ∑ z ∈ S, f z i) (hr : r ∈ S) (top : ∀ z ∈ S, z ≤ r) :
    ∀ i, 0 ≤ f r i := by
  have hrp := hz _ hr
  let w := fun (m : ℕ) i => ∑ z ∈ S, (z/r)^m * f z i
  have positive : ∀ m i, 0 ≤ w m i := by
    intro m
    induction m with
    | zero => simpa [w] using fun i => (test i).le
    | succ m ih =>
      intro i
      have eq : r*w (m+1) i = ∑ j, P i j * w m j := by
        simp only [w,mul_sum]
        rw [sum_comm (s:=univ)]
        apply sum_congr rfl
        intro z h
        have e := hf z h i
        unfold act at e
        calc
          r * ((z/r)^(m+1) * f z i) = (z/r)^m * (z * f z i) := by
            rw [pow_succ]; field_simp [hrp.ne']; ring
          _ = _ := by
            rw [←e,mul_sum]
            apply sum_congr rfl
            intro j _
            ring
      exact nonneg_of_mul_nonneg_right
        (eq.symm ▸ (sum_nonneg fun j _ => mul_nonneg (hp i j) (ih j))) hrp
  intro i
  have tend : Tendsto (fun m : ℕ => w m i) atTop (𝓝 (f r i)) := by
    let g := fun z : ℝ => if z=r then f z i else 0
    have gt : ∀ z ∈ S, Tendsto (fun m : ℕ => (z/r)^m * f z i) atTop (𝓝 (g z)) := by
      intro z h
      by_cases k : z=r
      · subst z
        simp [g,hrp.ne',tendsto_const_nhds]
      · have small := (div_lt_one hrp).mpr (lt_of_le_of_ne (top z h) k)
        have v := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hz z h).le hrp.le) small
        simpa [g,k] using v.mul_const (f z i)
    have b := tendsto_finset_sum S gt
    simpa [g,hr,w] using b
  exact ge_of_tendsto tend (eventually_of_forall fun m => positive m i)

theorem extract (h : Connected P) (hp : ∀ i j, 0 ≤ P i j)
    (S : Finset ℝ) (f : ℝ → I → ℝ)
    (hf : ∀ z ∈ S, Mode P z (f z)) (hz : ∀ z ∈ S, 0 < z)
    (test : ∀ i, 0 < ∑ z ∈ S, f z i) (hr : r ∈ S) (top : ∀ z ∈ S, z ≤ r)
    (live : ∃ i, f r i ≠ 0) : ∀ i, 0 < f r i := by
  have hn := leading_nonneg hp S f hf hz test hr top
  obtain ⟨a,ha⟩ := live
  intro i
  exact lt_of_le_of_ne (hn i) (fun e => ha (spread h hp (hf r hr) hn e.symm a))

#print axioms extract
#print axioms simple
#print axioms dominate
end OrbitPeak149
