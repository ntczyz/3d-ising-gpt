import Catalogue131
import BulkLimit131

namespace ShapeLimit131
open scoped BigOperators
open Catalogue131 Place131 BulkLimit131 Filter
noncomputable section

theorem axis_limit (d : ℕ) :
    Tendsto (fun n : ℕ => ((n+1-d:ℕ):ℝ)/((n:ℝ)+2)) atTop (nhds 1) := by
  have tail : Tendsto (fun n : ℕ => ((d:ℝ)+1)/((n:ℝ)+2)) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat ((d:ℝ)+1)).comp (tendsto_add_atTop_nat 2)
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub tail
  rw [sub_zero] at h
  apply h.congr' ((eventually_ge_atTop d).mono _)
  intro n hn
  have sub : d≤n+1 := by omega
  change 1-((d:ℝ)+1)/((n:ℝ)+2)=((n+1-d:ℕ):ℝ)/((n:ℝ)+2)
  rw [Nat.cast_sub sub]
  push_cast
  field_simp
  ring

theorem density {k : ℕ} {s : Finset Sparse57.Point} (hs : s∈catalog k) :
    Tendsto (fun n : ℕ => ((places n n n s).card:ℝ)/volume (n+1)) atTop (nhds 1) := by
  obtain ⟨ne,_,_⟩ := mem_catalog.mp hs
  have h := ((axis_limit (span s ne X)).mul (axis_limit (span s ne Y))).mul (axis_limit (span s ne Z))
  simp only [one_mul] at h
  convert h using 1
  funext n
  rw [places,dif_pos ne,count,volume]
  push_cast
  rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
  field_simp
  exact Or.inl (by ring)

/-- Each translation class has unit density in the bulk; three bonds per lattice site. -/
theorem bulk (k : ℕ) :
    (∑ s∈catalog k, Orbit131.weight k s) = 3*(CubicBranch130.coeff k:ℝ) := by
  let f := fun (n : ℕ) (s : Finset Sparse57.Point) =>
    ((places n n n s).card:ℝ)/volume (n+1)*Orbit131.weight k s
  have summands (s : Finset Sparse57.Point) (hs : s∈catalog k) :
      Tendsto (fun n => f n s) atTop (nhds (Orbit131.weight k s)) := by
    simpa only [f,one_mul] using (density hs).mul_const (Orbit131.weight k s)
  have total_limit := tendsto_finset_sum (catalog k) summands
  have idn (n : ℕ) : (∑ s∈catalog k, f n s)=
      total (n+1) k (RectGas130.inside (n+1) (n+1) (n+1))/volume (n+1) := by
    change _ = PowerSeries.coeff ℝ k (Pressure131.energy _ _ _ _)/_
    rw [←PhysicalSupport131.physical_F]
    change _ = PowerSeries.coeff ℝ k (Linked131.F CubicSupport131.per (brick n n n))/_
    rw [finite_formula,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    dsimp [f]
    ring
  simp_rw [idn] at total_limit
  exact tendsto_nhds_unique total_limit ((fixed_limit k).comp (tendsto_add_atTop_nat 1))
end
end ShapeLimit131
