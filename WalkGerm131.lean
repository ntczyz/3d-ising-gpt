import WalkSector131
import SizeEstimate131

namespace WalkGerm131
open scoped BigOperators
open DirectedSector131 LimitWall130 JetDisk130 CubeEstimate131
noncomputable section

def pieces : ℕ → List (ℝ × D)
  | 0 => [(1,1,1,1)]
  | n+1 => [(1,n+2,1,1),(-2,n+1,1,1),(1,n,1,1)]

theorem at_order (n k : ℕ) : linear (fun d => layer d k) (pieces n)=rodTerm k n := by
  cases n <;> simp only [linear,pieces,rodTerm,layer,one_mul,add_zero] <;>
    unfold RodCorrection131.energy RodInteraction131.localE RodTransfer131.rod <;> ring

theorem budget (n : ℕ) : Budget (fun k => rodTerm k n) radius (12*((n:ℝ)+4)) := by
  have b := linear_budget (pieces n)
  simp_rw [at_order] at b
  have h := SizeEstimate131.major_sum (pieces n)
  have cap : SizeEstimate131.bound (pieces n)≤12*((n:ℝ)+4) := by
    cases n <;> simp only [pieces,SizeEstimate131.bound,SizeEstimate131.major,abs_one,abs_neg,
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    all_goals norm_num
    all_goals linarith
  exact fun N => (b N).trans (h.trans cap)

def entry (w : ℝ) (n k : ℕ) := (3:ℝ)^n*(rodTerm k n*w^k)
def evaluated (w : ℝ) (n : ℕ) := (3:ℝ)^n*linear (fun d => value d w) (pieces n)

theorem row_sum (w : ℝ) (n : ℕ) (hw : |w|≤radius) :
    HasSum (entry w n) (evaluated w n) := by
  have h := (scalar_value (pieces n) w hw).mul_left ((3:ℝ)^n)
  simpa only [at_order,entry,evaluated] using h

theorem bound_row (n : ℕ) (w : ℝ) (h0 : 0≤w) (small : w≤radius/2) :
    (∑' k : ℕ,‖entry w n k‖)≤12*((n:ℝ)+4)*(3/16:ℝ)^n := by
  let B:=12*((n:ℝ)+4)
  have rpos : 0<radius := by norm_num
  have hw : |w|≤radius := by rw [abs_of_nonneg h0]; linarith
  have babs : Budget (fun k => |rodTerm k n|) radius B := by
    simpa only [Budget,Real.norm_eq_abs,abs_abs] using budget n
  have tail:=remainder rpos babs w hw (4*n+6)
  have zz : (∑ k∈Finset.range (4*n+6), |rodTerm k n| *w^k)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [WalkSector131.below _ _ (Finset.mem_range.mp hk),abs_zero,zero_mul]
  rw [zz,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h0] at tail
  have factor : (w/radius)^(4*n+6)≤(1/16:ℝ)^n := by
    have ratio : w/radius≤1/2 := (div_le_iff rpos).mpr (by linarith)
    calc
      _ ≤ (1/2:ℝ)^(4*n+6) := pow_le_pow_left (by positivity) ratio _
      _ ≤ (1/2:ℝ)^(4*n) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1/16:ℝ)^n := by rw [pow_mul]; norm_num
  have bpos : 0≤B := by dsimp [B]; positivity
  simp only [entry,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg h0,abs_of_pos (by norm_num : (0:ℝ)<3),tsum_mul_left]
  calc
    _ ≤ (3:ℝ)^n*((1/16:ℝ)^n*B) := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (tail.trans (mul_le_mul_of_nonneg_right factor bpos))) (by positivity)
    _ = _ := by rw [←mul_assoc,←mul_pow]; norm_num; ring

theorem absolute_double (w : ℝ) (h0 : 0≤w) (small : w≤radius/2) :
    Summable (fun t : ℕ×ℕ => ‖entry w t.1 t.2‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  have hw : |w|≤radius := by rw [abs_of_nonneg h0]; linarith [show 0<radius by norm_num]
  constructor
  · intro n
    have h:=(absolute (by norm_num : 0<radius) (budget n) w hw).mul_left ((3:ℝ)^n)
    simpa only [entry,norm_mul,Real.norm_of_nonneg (show (0:ℝ)≤3 by norm_num),norm_pow] using h
  · apply Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) (fun n => bound_row n w h0 small)
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(3/16:ℝ)‖<1)
    have g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/16) (by norm_num)).mul_left (4:ℝ)
    convert (h.add g).mul_left (12:ℝ) using 1
    funext n; simp only [pow_one]; ring

theorem columns (w : ℝ) (k : ℕ) : (∑' n : ℕ,entry w n k)=contribution k*w^k := by
  rw [tsum_eq_sum (s:=lengths k) (fun n hn => ?_),sector_by_transfer,Finset.sum_mul]
  · exact Finset.sum_congr rfl (fun n _ => by unfold entry; ring)
  · have low : k<4*n+6 := by
      by_contra! h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)
    simp only [entry,WalkSector131.below n k low,zero_mul,mul_zero]

/-- On their common low-temperature interval, summing real finite-rod energies and
    summing the selected coefficients of the actual 3D observable give the same value. -/
theorem real_germ (w : ℝ) (h0 : 0≤w) (small : w≤radius/2) :
    (∑' n : ℕ,evaluated w n)=∑' k : ℕ,contribution k*w^k := by
  have hw : |w|≤radius := by rw [abs_of_nonneg h0]; linarith [show 0<radius by norm_num]
  have abs := (absolute_double w h0 small).of_norm
  have swap := tsum_comm (f:=entry w) abs
  simp_rw [(row_sum _ _ hw).tsum_eq,columns] at swap
  exact swap.symm
end
end WalkGerm131
