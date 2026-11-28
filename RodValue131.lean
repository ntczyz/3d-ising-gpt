import CubeEstimate131
import WalkEnergy131

namespace RodValue131
open scoped BigOperators
open RectGas130 PhysicalSupport131 CubicSupport131 WalkConvergence131
open RodTransfer131 (rod)
noncomputable section

theorem wall_sizes (X Y Z : ℕ) (v : ℕ → ℝ) :
    (∑ d : (grid X Y Z).Config (inside X Y Z),v d.val.card)=
      ∑ s∈(region X Y Z).powerset,v (per s) := by
  classical
  symm
  rw [←Finset.sum_coe_sort]
  apply Fintype.sum_equiv ((states X Y Z).trans (shellWall X Y Z false))
  intro s
  change v (per s.val)=v (occupied X Y Z (extend (fill s))).card
  rw [per,←actual_boundary s,Finset.card_map]

theorem deleted (X Y Z : ℕ) (u : Finset Bond) (e : Bond) (w : ℝ) :
    2*((grid X Y Z).Z (fun _ => w) u-(grid X Y Z).Z (fun _ => w) (u.erase e))=
      ∑ d : (grid X Y Z).Config u,if e∈d.val then 2*w^d.val.card else 0 := by
  let G := grid X Y Z
  calc
    _ = G.Z (fun _ => w) u-(2*G.Z (fun _ => w) (u.erase e)-G.Z (fun _ => w) u) := by dsimp [G]; ring
    _ = _ := by
      rw [←signed_gas X Y Z (fun _ => w) u e]
      unfold WallGas130.Grid.Z
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hit : e∈d.val
      · simp [marked,hit]
        ring
      · simp [marked,hit]

theorem total (X Y Z : ℕ) (u : Finset Bond) (w : ℝ) (nz : (grid X Y Z).Z (fun _ => w) u≠0) :
    (∑ e∈u,2*(1-(grid X Y Z).Z (fun _ => w) (u.erase e)/(grid X Y Z).Z (fun _ => w) u))*
      (grid X Y Z).Z (fun _ => w) u =
      ∑ d : (grid X Y Z).Config u,2*(d.val.card:ℝ)*w^d.val.card := by
  have factor (e : Bond) :
      2*(1-(grid X Y Z).Z (fun _ => w) (u.erase e)/(grid X Y Z).Z (fun _ => w) u)*
        (grid X Y Z).Z (fun _ => w) u =
      ∑ d : (grid X Y Z).Config u,if e∈d.val then 2*w^d.val.card else 0 := by
    rw [←deleted]
    field_simp
  rw [Finset.sum_mul,Finset.sum_congr rfl (fun e _ => factor e),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [←Finset.sum_filter]
  have cut : u.filter (fun e => e∈d.val)=d.val := by
    ext e
    exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨d.property.1 h,h⟩⟩
  rw [cut,Finset.sum_const,nsmul_eq_mul]
  ring

theorem partition (w : ℝ) (n : ℕ) :
    (grid (n+1) 2 2).Z (fun _ => w) (inside (n+1) 2 2)=q w n := by
  unfold WallGas130.Grid.Z
  simp only [Finset.prod_const]
  exact wall_sizes _ _ _ (fun j => w^j)

theorem physical_sum (w : ℝ) (n : ℕ) (hw : 0≤w) :
    CubeEstimate131.value (n,1,1) w=
      (∑ s∈(rod n).powerset,2*(per s:ℝ)*w^per s)/q w n := by
  have positive : 0<q w n := lt_of_lt_of_le zero_lt_one (q_one_le w n hw)
  apply (eq_div_iff positive.ne').mpr
  have idn := total (n+1) 2 2 (inside (n+1) 2 2) w (by rw [partition]; exact positive.ne')
  change (∑ e∈inside (n+1) 2 2,2*(1-(grid (n+1) 2 2).Z (fun _ => w) ((inside (n+1) 2 2).erase e)/
    (grid (n+1) 2 2).Z (fun _ => w) (inside (n+1) 2 2)))*q w n=_
  rw [←partition]
  exact idn.trans (wall_sizes _ _ _ (fun j => 2*(j:ℝ)*w^j))

theorem exact_mean (w : ℝ) (n : ℕ) (hw : 0≤w) :
    CubeEstimate131.value (n,1,1) w=2*WalkEnergy131.mean w n := by
  rw [physical_sum _ _ hw,WalkEnergy131.mean,WalkEnergy131.numerator,←mul_div_assoc,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem true_derivative (w : ℝ) (n : ℕ) (hw : 0<w) :
    CubeEstimate131.value (n,1,1) w=2*w*deriv (fun z => q z n) w/q w n := by
  rw [exact_mean _ _ hw.le,(WalkEnergy131.q_diff w n hw).deriv,WalkEnergy131.mean]
  have nz : q w n≠0 := (lt_of_lt_of_le zero_lt_one (q_one_le w n hw.le)).ne'
  field_simp [hw.ne',nz]
  ring

theorem low_temperature (w : ℝ) (n : ℕ) (hw : 0<w) (low : w≤JetDisk130.radius) :
    HasSum (fun k => CubeEstimate131.layer (n,1,1) k*w^k)
      (2*w*deriv (fun z => q z n) w/q w n) := by
  have small : |w|≤JetDisk130.radius := (abs_of_pos hw).trans_le low
  have h := (LimitWall130.absolute (by norm_num : 0<JetDisk130.radius)
    (CubeEstimate131.layer_budget (n,1,1)) w small).of_norm.hasSum
  rw [CubeEstimate131.physical_value _ _ small,true_derivative _ _ hw] at h
  exact h

end
end RodValue131
