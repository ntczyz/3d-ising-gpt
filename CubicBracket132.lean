import CubicClosure132
namespace CubicBracket132
open Sparse57 (Point)
open Incident102 (Edge tip)
open CoreGeometry105 (level)
open CubeInfluence132 (tail head)
open CoreBox105 (induced)
open CubicClosure132
open Filter
noncomputable section

theorem nested (K : ℝ) (hk : 0<K) (n : ℕ) :
    let w:=Real.exp (-2*K)
    approximation w (2*n)≤approximation w (2*(n+1)) ∧
      approximation w (2*(n+1)+1)≤approximation w (2*n+1) := by
  let w:=Real.exp (-2*K)
  have hw : 0<w := Real.exp_pos _
  have lt : w<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have p : 0≤4/(1-w^2) := div_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_one _ hw.le lt.le))
  have eventually : ∀ᶠ _D : Finset Point in atTop,approximation w (2*n)≤approximation w (2*(n+1)) ∧
      approximation w (2*(n+1)+1)≤approximation w (2*n+1) := by
    filter_upwards [eventually_ge_atTop (CoreBox105.footprint 1),
      CubicMaskLimit132.eventual_local w (2*n) {central},
      CubicMaskLimit132.eventual_local w (2*(n+1)) {central},
      CubicMaskLimit132.eventual_local w (2*(n+1)+1) {central},
      CubicMaskLimit132.eventual_local w (2*n+1) {central}] with D inc l r u t
    have h0 : level 0 0∈D := inc (by simp [CoreBox105.footprint])
    have h1 : level 1 0∈D := inc (by simp [CoreBox105.footprint])
    let o : D:=⟨level 0 0,h0⟩
    have he : central∈induced D := (CoreBox105.induced_spec D central).mpr ⟨endpoints.1 ▸ h0,endpoints.2 ▸ h1⟩
    have h:=MaskBracket132.nested (tail o) (head o) w hw lt
      (MaskBracket132.increasing_event (E:=induced D) {central}) n
    have e (j : ℕ) := BondIter132.exact (tail o) (head o) w hw lt j (Finset.singleton_subset_iff.mpr he)
    rw [←e,←e,←e,←e,l o,r o,u o,t o] at h
    exact ⟨sub_le_sub_right (mul_le_mul_of_nonneg_left h.1 p) 1,sub_le_sub_right (mul_le_mul_of_nonneg_left h.2 p) 1⟩
  exact eventually.exists.choose_spec

theorem criterion (w : ℝ) :
    bound w<1 ↔ 0<w^12+2*w^6+11*w^2-10 := by
  rw [bound,div_lt_one (sq_pos_of_pos (by positivity : 0<1+w^6))]
  constructor <;> intro h <;> nlinarith only [h]

/-- At these temperatures the contraction estimate cannot force the nested bounds together. -/
theorem outside (w : ℝ) (hw : 0≤w) (h : w≤2/3) : 5<bound w := by
  have a:=pow_le_pow_left hw h 2
  have b:=pow_le_pow_left hw h 6
  have c:=pow_le_pow_left hw h 12
  rw [bound,lt_div_iff (sq_pos_of_pos (by positivity : 0<1+w^6))]
  nlinarith only [a,b,c]

#print axioms nested
#print axioms outside
end
end CubicBracket132
