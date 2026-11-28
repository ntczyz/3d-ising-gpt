import JetDisk130
import EvalWall130
import LimitWall130
import Mathlib.Analysis.Complex.Basic

namespace RealJetValue130
open scoped BigOperators
open JetDisk130 WallGas130 RectGas130
noncomputable section

variable {B F : Type} [DecidableEq B] [NormedField F] [CompleteSpace F]
def lifted (φ : ℝ →+* F) (f : Series) (k : Nat) : F := φ (c f k)

theorem partition_coeff (G : Grid B) (u : Finset B) (k : Nat) :
    c (G.Z weights u) k = ∑ p : G.Config u, if k=p.val.card then (1:ℝ) else 0 := by
  simp only [c,Grid.Z,weights,Finset.prod_const,map_sum,PowerSeries.coeff_X_pow]

theorem partition_support (G : Grid B) (u : Finset B) (k : Nat) (h : u.card<k) :
    c (G.Z weights u) k=0 := by
  rw [partition_coeff]
  apply Finset.sum_eq_zero
  intro p _
  have h' := Finset.card_le_card p.property.1
  exact if_neg (by omega)

theorem partition_absolute (G : Grid B) (φ : ℝ →+* F) (u : Finset B) (z : F) :
    Summable (fun k => ‖lifted φ (G.Z weights u) k * z^k‖) := by
  apply summable_of_ne_finset_zero (s:=Finset.range (u.card+1))
  intro k hk
  rw [Finset.mem_range] at hk
  simp [lifted,partition_support G u k (by omega)]

theorem partition_value (G : Grid B) (φ : ℝ →+* F) (u : Finset B) (z : F) :
    EvalWall130.value (lifted φ (G.Z weights u)) z = G.Z (fun _ => z) u := by
  classical
  unfold EvalWall130.value
  rw [tsum_eq_sum (s:=Finset.range (u.card+1)) (fun k hk => by
    rw [Finset.mem_range] at hk
    simp [lifted,partition_support G u k (by omega)])]
  simp only [lifted,partition_coeff,map_sum,Finset.sum_mul]
  simp only [Grid.Z,Finset.prod_const]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  have h := Finset.card_le_card p.property.1
  rw [Finset.sum_eq_single_of_mem p.val.card (Finset.mem_range.mpr (by omega))]
  · simp
  · intro k _ hn
    simp [hn]

theorem defect_budget (φ : ℝ →+* F) (isom : ∀ x, ‖φ x‖=|x|)
    (X Y Z : Nat) (u : Finset Bond) (a : Bond) :
    LimitWall130.Budget (lifted φ (defectSeries (grid X Y Z) u a)) radius (2/25) := by
  intro N
  cases N with
  | zero => norm_num
  | succ k =>
    simp only [lifted,isom]
    exact true_coefficients k X Y Z u a

theorem defect_value (φ : ℝ →+* F) (isom : ∀ x, ‖φ x‖=|x|)
    (X Y Z : Nat) (u : Finset Bond) (a : Bond) (z : F) (hz : ‖z‖≤radius) :
    EvalWall130.value (lifted φ (defectSeries (grid X Y Z) u a)) z =
      2*(1-(grid X Y Z).Z (fun _ => z) (u.erase a)/(grid X Y Z).Z (fun _ => z) u) := by
  let G := grid X Y Z
  let Q := G.Z weights u
  let T := G.Z weights (u.erase a)
  let D := defectSeries G u a
  let H := fun k => lifted φ Q k - (lifted φ T k+lifted φ T k-lifted φ Q k)
  have conv (k : Nat) :
      H k=∑ p∈Finset.antidiagonal k,lifted φ D p.1*lifted φ Q p.2 := by
    have id := defect_identity G u a
    change D*Q=Q-(2*T-Q) at id
    rw [two_mul] at id
    have h := congrArg (fun f : Series => φ (PowerSeries.coeff ℝ k f)) id
    simpa only [H,lifted,c,PowerSeries.coeff_mul,map_sum,map_mul,map_sub,map_add] using h.symm
  have ad := LimitWall130.absolute (by norm_num : 0<radius) (defect_budget φ isom X Y Z u a) z hz
  have aq := partition_absolute G φ u z
  have at' := partition_absolute G φ (u.erase a) z
  have cq := (aq.of_norm.hasSum.sub ((at'.of_norm.hasSum.add at'.of_norm.hasSum).sub aq.of_norm.hasSum))
  have vh : EvalWall130.value H z = EvalWall130.value (lifted φ Q) z -
      (EvalWall130.value (lifted φ T) z+EvalWall130.value (lifted φ T) z-EvalWall130.value (lifted φ Q) z) := by
    unfold EvalWall130.value
    simpa only [H,sub_mul,add_mul] using cq.tsum_eq
  have prod := EvalWall130.cauchy _ _ _ z ad aq conv
  change EvalWall130.value (lifted φ D) z * EvalWall130.value (lifted φ Q) z = _ at prod
  rw [vh] at prod
  dsimp only [Q,T] at prod
  rw [partition_value,partition_value] at prod
  have nz := DiskGas130.zero_free G (fun _ => z) (26/25) (by norm_num)
    (RectGas130.budget X Y Z _ (fun _ => hz)) u
  change EvalWall130.value (lifted φ D) z = 2*(1-G.Z (fun _ => z) (u.erase a)/G.Z (fun _ => z) u)
  field_simp [nz]
  linear_combination prod

theorem real_value (X Y Z : Nat) (u : Finset Bond) (a : Bond) (w : ℝ) (hw : |w|≤radius) :
    (∑' k, c (defectSeries (grid X Y Z) u a) k*w^k)=
      2*(1-(grid X Y Z).Z (fun _ => w) (u.erase a)/(grid X Y Z).Z (fun _ => w) u) :=
  defect_value (RingHom.id ℝ) (fun _ => rfl) X Y Z u a w hw

theorem complex_value (X Y Z : Nat) (u : Finset Bond) (a : Bond) (w : ℂ) (hw : ‖w‖≤radius) :
    (∑' k, (c (defectSeries (grid X Y Z) u a) k : ℂ)*w^k)=
      2*(1-(grid X Y Z).Z (fun _ => w) (u.erase a)/(grid X Y Z).Z (fun _ => w) u) :=
  defect_value (algebraMap ℝ ℂ) Complex.norm_real X Y Z u a w hw

-- At a real activity, identify the sum directly with the endpoint spin defect.
theorem free_spin_value (X Y Z : Nat) (a : Bond) (ha : a∈sites X Y Z) (w : ℝ) (hw : |w|≤radius) :
    (∑' k,c (defectSeries (grid X Y Z) (sites X Y Z) a) k*w^k)=
      1-(∑ s : vertices X Y Z → Bool,observable X Y Z (fun _ => w) a s)/
        (∑ s : vertices X Y Z → Bool,spinWt X Y Z (fun _ => w) s) := by
  rw [real_value _ _ _ _ _ _ hw]
  simp only [observable_eq (fun _ => w) ha,spinWt,signed_free,physical]
  have nz := DiskGas130.zero_free (grid X Y Z) (fun _ => w) (26/25) (by norm_num)
    (RectGas130.budget X Y Z _ (fun _ => hw)) (sites X Y Z)
  field_simp [nz]
  ring

theorem shell_spin_value (X Y Z : Nat) (root : Bool) (a : Bond) (ha : a∈sites X Y Z)
    (w : ℝ) (hw : |w|≤radius) :
    let S := {s : vertices X Y Z → Bool // AllShell root s}
    (∑' k,c (defectSeries (grid X Y Z) (inside X Y Z) a) k*w^k)=
      1-(∑ s : S,observable X Y Z (fun _ => w) a s.val)/
        (∑ s : S,spinWt X Y Z (fun _ => w) s.val) := by
  dsimp only
  rw [real_value _ _ _ _ _ _ hw]
  simp only [observable_eq (fun _ => w) ha,spinWt,signed_shell,physical_shell]
  have nz := DiskGas130.zero_free (grid X Y Z) (fun _ => w) (26/25) (by norm_num)
    (RectGas130.budget X Y Z _ (fun _ => hw)) (inside X Y Z)
  field_simp [nz]
  ring

end
end RealJetValue130
