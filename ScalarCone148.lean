import ThermoTail148
import Mathlib.Analysis.SpecificLimits.Normed

namespace ScalarCone148
open ThermoTail148 Filter Finset
open scoped BigOperators Topology
noncomputable section

-- L m = log W_m, u = log(2 sinh(2K)).  The input is the finite
-- checkerboard estimate. No limit of L is assumed.
def estimate (L : ℕ → ℝ) (u : ℝ) (m : ℕ) := u/2+3*L m/(4*(m:ℝ)^3)

theorem error (s C : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ) (u : ℝ)
    (m : ℕ) (hm : 3≤m)
    (lo : s*inner (m-3)-C*(m:ℝ)^2 ≤ L m)
    (hi : L m ≤ s*outer m+C*(m:ℝ)^2) :
    |estimate L u m - (s+u)/2| ≤ (3*(2*C+10*s)/8)/m := by
  have hp : 0<(m:ℝ) := Nat.cast_pos.mpr (by omega)
  have h := cubic_bounds s (2*C) hs m hm (2*L m) (by linarith) (by linarith)
  let m3 := (m:ℝ)^3
  have mpos : 0<m3 := pow_pos hp _
  have e : estimate L u m - (s+u)/2 = (3*L m/4-s*m3/2)/m3 := by
    dsimp [estimate,m3]
    field_simp
    ring
  have e' : (3*(2*C+10*s)/8)/(m:ℝ) =
      (3*(2*C+10*s)*(m:ℝ)^2/8)/m3 := by
    dsimp [m3]
    field_simp
    ring
  rw [e,e',abs_div,abs_of_pos mpos]
  apply div_le_div_of_nonneg_right _ mpos.le
  dsimp [m3]
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

theorem doubled (f : ℕ → ℝ) (p B : ℝ)
    (h : ∀ n : ℕ, |f n-p| ≤ B*(1/2:ℝ)^n) :
    Summable (fun n => |f (n+1)-f n|) ∧
    HasSum (fun n => f (n+1)-f n) (p-f 0) := by
  have geo := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (B*3/2)
  have bound (n : ℕ) : |f (n+1)-f n| ≤ B*3/2*(1/2:ℝ)^n := by
    calc
      _ ≤ |f (n+1)-p|+|f n-p| := by
        rw [← Real.dist_eq,← Real.dist_eq,← Real.dist_eq,dist_comm (f n) p]
        exact dist_triangle _ _ _
      _ ≤ _ := by rw [show B*3/2*(1/2:ℝ)^n=B*(1/2:ℝ)^(n+1)+B*(1/2:ℝ)^n by ring]; exact add_le_add (h _) (h _)
  have summ := Summable.of_nonneg_of_le (fun n => abs_nonneg _) bound geo.summable
  have hf : Tendsto f atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have l := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤1/2) (by norm_num)).const_mul B
    rw [mul_zero] at l
    apply squeeze_zero (fun _ => dist_nonneg) _ l
    intro n
    rw [Real.dist_eq]
    exact h n
  have s : Summable (fun n => f (n+1)-f n) := summable_abs_iff.mp summ
  refine ⟨summ,s.hasSum_iff_tendsto_nat.mpr ?_⟩
  simp_rw [sum_range_sub]
  exact hf.sub_const _

theorem series (s C : ℝ) (hs : 0 ≤ s) (L : ℕ → ℝ) (u : ℝ)
    (lo : ∀ m ≥ 4, s*inner (m-3)-C*(m:ℝ)^2 ≤ L m)
    (hi : ∀ m ≥ 4, L m ≤ s*outer m+C*(m:ℝ)^2) :
    let f := fun n : ℕ => estimate L u (4*2^n)
    Summable (fun n => |f (n+1)-f n|) ∧
    HasSum (fun n => f (n+1)-f n) ((s+u)/2-estimate L u 4) := by
  dsimp only
  refine doubled (fun n => estimate L u (4*2^n)) _ (3*(2*C+10*s)/32) ?_
  intro n
  have hp : 0 < (2:ℕ)^n := by positivity
  have hm : 4 ≤ 4*2^n := by omega
  refine (error s C hs L u _ (by omega) (lo _ hm) (hi _ hm)).trans ?_
  push_cast
  rw [div_pow,one_pow]
  exact le_of_eq (by field_simp; ring_nf; simp)

#print axioms error
#print axioms doubled
#print axioms series
end
end ScalarCone148
