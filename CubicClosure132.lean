import CubicMaskLimit132
import MaskBracket132
namespace CubicClosure132
open Incident102 (Edge tip)
open Sparse57 (Point)
open CoreGeometry105 (level)
open CubeInfluence132 (tail head)
open CoreBox105 (induced)
open Filter
open scoped Topology BigOperators
noncomputable section

def central : Edge := (level 0 0,0)
theorem endpoints : central.1=level 0 0 ∧ tip central=level 1 0 := by decide
def bound (w : ℝ) := 11*(1-w^2)/(1+w^6)^2
def approximation (w : ℝ) (n : ℕ) :=
  4/(1-w^2)*CubicMaskLimit132.value w n {central}-1

theorem finite {D : Finset Point} (inside : CoreBox105.footprint 1⊆D) (K : ℝ) (hk : 0<K)
    (n : ℕ) (room : CubicMaskLimit132.collar n (CubicMaskLimit132.vertices {central})⊆D) :
    let w:=Real.exp (-2*K)
    |approximation w n-PhysicalScale105.box D 1 K|≤4/(1-w^2)*(bound w)^n := by
  let w:=Real.exp (-2*K)
  have hw : 0<w := Real.exp_pos _
  have lt : w<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h0 : level 0 0∈D:=inside (by simp [CoreBox105.footprint])
  have h1 : level 1 0∈D:=inside (by simp [CoreBox105.footprint])
  let o : D:=⟨level 0 0,h0⟩
  have he : central∈induced D := (CoreBox105.induced_spec D central).mpr
    ⟨endpoints.1 ▸ h0,endpoints.2 ▸ h1⟩
  have non : 0≤bound w := by
    unfold bound
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_one _ hw.le lt.le))) (sq_nonneg _)
  have obs:=BondIter132.finite_error (tail o) (head o) (induced D) K hk (bound w) non
    (fun _ hj => CubeInfluence132.row o Finset.Subset.rfl hj w hw.le lt.le) n he
    (CubeInfluence132.no_loop o Finset.Subset.rfl he)
  dsimp only at obs
  rw [CubicMaskLimit132.local_value w n _ o room] at obs
  dsimp only
  unfold PhysicalScale105.box
  rw [dif_pos inside]
  simpa only [endpoints.1,endpoints.2,approximation,GibbsMono105.corr,tail,head,o,w] using obs

theorem physical_error (K : ℝ) (hk : 0<K) (n : ℕ) :
    let w:=Real.exp (-2*K)
    |approximation w n-FreeState105.correlation K 1|≤4/(1-w^2)*(bound w)^n := by
  have h:=FreeState105.exists_free K hk.le 1
  change Tendsto (fun D => PhysicalScale105.box D 1 K) atTop (𝓝 (FreeState105.correlation K 1)) at h
  apply le_of_tendsto ((tendsto_const_nhds.sub h).abs)
  filter_upwards [eventually_ge_atTop (CoreBox105.footprint 1),
    eventually_ge_atTop (CubicMaskLimit132.collar n (CubicMaskLimit132.vertices {central}))] with D hD size
  exact finite hD K hk n size

theorem exact_limit (K : ℝ) (hk : 0<K) (small : bound (Real.exp (-2*K))<1) :
    Tendsto (approximation (Real.exp (-2*K))) atTop (𝓝 (FreeState105.correlation K 1)) := by
  let w:=Real.exp (-2*K)
  have lt : w<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have nn : 0≤bound w := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr
    (pow_le_one _ (Real.exp_pos _).le lt.le))) (sq_nonneg _)
  have t:=tendsto_pow_atTop_nhds_zero_of_lt_one nn small
  apply tendsto_iff_dist_tendsto_zero.mpr
  change Tendsto (fun n : ℕ => |approximation w n-FreeState105.correlation K 1|) atTop (𝓝 0)
  have tail : Tendsto (fun n : ℕ => 4/(1-w^2)*(bound w)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using t.const_mul (4/(1-w^2))
  apply squeeze_zero (fun n => abs_nonneg _) _ tail
  intro n
  exact physical_error K hk n

theorem finite_sandwich {D : Finset Point} (inside : CoreBox105.footprint 1⊆D) (K : ℝ) (hk : 0<K) (n : ℕ)
    (low : CubicMaskLimit132.collar (2*n) (CubicMaskLimit132.vertices {central})⊆D)
    (high : CubicMaskLimit132.collar (2*n+1) (CubicMaskLimit132.vertices {central})⊆D) :
    let w:=Real.exp (-2*K)
    approximation w (2*n)≤PhysicalScale105.box D 1 K ∧ PhysicalScale105.box D 1 K≤approximation w (2*n+1) := by
  let w:=Real.exp (-2*K)
  have h0 : level 0 0∈D:=inside (by simp [CoreBox105.footprint])
  have h1 : level 1 0∈D:=inside (by simp [CoreBox105.footprint])
  let o : D:=⟨level 0 0,h0⟩
  have he : central∈induced D := (CoreBox105.induced_spec D central).mpr ⟨endpoints.1 ▸ h0,endpoints.2 ▸ h1⟩
  have obs:=MaskBracket132.finite_brackets (tail o) (head o) (induced D) K hk he
    (CubeInfluence132.no_loop o Finset.Subset.rfl he) n
  dsimp only at obs
  rw [CubicMaskLimit132.local_value w _ _ o low,CubicMaskLimit132.local_value w _ _ o high] at obs
  dsimp only
  unfold PhysicalScale105.box
  rw [dif_pos inside]
  simpa only [endpoints.1,endpoints.2,approximation,GibbsMono105.corr,tail,head,o,w] using obs

theorem brackets (K : ℝ) (hk : 0<K) (n : ℕ) :
    let w:=Real.exp (-2*K)
    approximation w (2*n)≤FreeState105.correlation K 1 ∧
      FreeState105.correlation K 1≤approximation w (2*n+1) := by
  let w:=Real.exp (-2*K)
  have h:=FreeState105.exists_free K hk.le 1
  change Tendsto (fun D => PhysicalScale105.box D 1 K) atTop (𝓝 (FreeState105.correlation K 1)) at h
  have bnd : ∀ᶠ D : Finset Point in atTop,approximation w (2*n)≤PhysicalScale105.box D 1 K ∧
      PhysicalScale105.box D 1 K≤approximation w (2*n+1) := by
    filter_upwards [eventually_ge_atTop (CoreBox105.footprint 1),
      eventually_ge_atTop (CubicMaskLimit132.collar (2*n) (CubicMaskLimit132.vertices {central})),
      eventually_ge_atTop (CubicMaskLimit132.collar (2*n+1) (CubicMaskLimit132.vertices {central}))] with D hD lo hi
    exact finite_sandwich hD K hk n lo hi
  exact ⟨ge_of_tendsto h (bnd.mono (fun _ b => b.1)),le_of_tendsto h (bnd.mono (fun _ b => b.2))⟩

#print axioms exact_limit
#print axioms brackets
end
end CubicClosure132
