import RingBudget132
import RingColumn132
import BranchReal132

namespace RingGerm132
open JetDisk130 (radius c)
open RingCount132 (rings)
open BranchWiener132 RingBudget132 CyclePolynomial132
open scoped BigOperators
noncomputable section

def entry (w : ℝ) (n k : ℕ) := ((rings n).card:ℝ)*(c (interaction n) k*w^k)
def evaluated (w : ℝ) (n : ℕ) := ((rings n).card:ℝ)*val w (interaction n)
def coefficient (k : ℕ) := ∑ s∈CycleSector132.sector k,c (interaction s.card) k
theorem positive_len {n : ℕ} (h : (rings n).Nonempty) : 0<n := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨_,eqn,hs,_⟩ := RingCount132.rings_iff.mp hs
  rw [←eqn]
  exact Finset.card_pos.mpr hs
theorem below {n k : ℕ} (h : (rings n).Nonempty) (lo : k<4*n) : c (interaction n) k=0 := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨hr,rfl,_⟩ := RingCount132.rings_iff.mp hs
  exact RingColumn132.vanish hr lo
theorem row_sum (w : ℝ) (n : ℕ) (hw : |w|≤radius) :
    HasSum (entry w n) (evaluated w n) := by
  by_cases live : (rings n).Nonempty
  · exact ((absolute ⟨_,interaction_bound n (positive_len live)⟩ hw).of_norm.hasSum).mul_left _
  · change HasSum (fun k => ((rings n).card:ℝ)*(c (interaction n) k*w^k)) _
    simp [evaluated,Finset.not_nonempty_iff_eq_empty.mp live,hasSum_zero]
theorem bound_row (w : ℝ) (n : ℕ) (pos : 0≤w) (cold : w≤radius/2) :
    (∑' k : ℕ,‖entry w n k‖)≤allowance n*(6/16:ℝ)^n := by
  by_cases live : (rings n).Nonempty
  case neg =>
    simp only [entry,Finset.not_nonempty_iff_eq_empty.mp live,Finset.card_empty,Nat.cast_zero,zero_mul,norm_zero,tsum_zero]
    exact mul_nonneg (allowance_nonneg _) (by positivity)
  have rp : 0<radius := by norm_num
  have hw : |w|≤radius := by rw [abs_of_nonneg pos]; linarith
  have budget := BranchWiener132.budget (interaction_bound n (positive_len live))
  have absb : LimitWall130.Budget (fun k => |c (interaction n) k|) radius (allowance n) := by
    simpa only [LimitWall130.Budget,Real.norm_eq_abs,abs_abs] using budget
  have t := LimitWall130.remainder rp absb w hw (4*n)
  have z : (∑ k∈Finset.range (4*n),|c (interaction n) k| *w^k)=0 :=
    Finset.sum_eq_zero (fun k hk => by rw [below live (Finset.mem_range.mp hk),abs_zero,zero_mul])
  rw [z,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg pos] at t
  have sm : (w/radius)^(4*n)≤(1/16:ℝ)^n := by
    calc
      _ ≤ (1/2:ℝ)^(4*n) := pow_le_pow_left (by positivity) ((div_le_iff rp).mpr (by linarith)) _
      _ = _ := by rw [pow_mul]; norm_num
  have card : ((rings n).card:ℝ)≤(6:ℝ)^n := by exact_mod_cast RingCount132.count_le n
  have counts_pos : (0:ℝ) ≤ (rings n).card := by positivity
  simp only [entry,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg pos,abs_of_nonneg counts_pos,tsum_mul_left]
  calc
    _ ≤ (6:ℝ)^n*((1/16:ℝ)^n*allowance n) := mul_le_mul card
      ((le_abs_self _).trans (t.trans (mul_le_mul_of_nonneg_right sm (allowance_nonneg n))))
      (tsum_nonneg (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg pos _))) (by positivity)
    _ = _ := by rw [←mul_assoc,←mul_pow]; ring
theorem absolute_double (w : ℝ) (pos : 0≤w) (cold : w≤radius/2) :
    Summable (fun t : ℕ×ℕ => ‖entry w t.1 t.2‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  have hw : |w|≤radius := by rw [abs_of_nonneg pos]; linarith [show 0<radius by norm_num]
  constructor
  · intro n
    by_cases live : (rings n).Nonempty
    · have h := (absolute ⟨_,interaction_bound n (positive_len live)⟩ hw).mul_left ((rings n).card:ℝ)
      simpa only [entry,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] using h
    · simp [entry,Finset.not_nonempty_iff_eq_empty.mp live,summable_zero]
  · apply Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
      (fun n => bound_row w n pos cold)
    have h := summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(6/16:ℝ)‖<1)
    have g := (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(6/16:ℝ)‖<1)).mul_left 4
    have j := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤6/16) (by norm_num)).mul_left (4:ℝ)
    convert ((h.add g).add j).mul_left (constant+6) using 1
    funext n; unfold allowance; ring
theorem columns (w : ℝ) (k : ℕ) : (∑' n : ℕ,entry w n k)=coefficient k*w^k := by
  rw [tsum_eq_sum (s:=Finset.range (k+1)) (fun n out => ?_),coefficient,RingColumn132.column,Finset.sum_mul]
  · exact Finset.sum_congr rfl (fun _ _ => by unfold entry; ring)
  · by_cases live : (rings n).Nonempty
    · have lt : k<n := by simp at out; omega
      simp [entry,below live (by omega : k<4*n)]
    · simp [entry,Finset.not_nonempty_iff_eq_empty.mp live]
theorem real_germ (w : ℝ) (pos : 0≤w) (cold : w≤radius/2) :
    (∑' n : ℕ,evaluated w n)=∑' k : ℕ,coefficient k*w^k := by
  have hw : |w|≤radius := by rw [abs_of_nonneg pos]; linarith [show 0<radius by norm_num]
  have eqn := tsum_comm (f:=entry w) (absolute_double w pos cold).of_norm
  simp_rw [(row_sum _ _ hw).tsum_eq,columns] at eqn
  exact eqn.symm
theorem absolute_rows (w : ℝ) (pos : 0≤w) (cold : w≤radius/2) :
    Summable (fun n : ℕ => ‖evaluated w n‖) := by
  have hw : |w|≤radius := by rw [abs_of_nonneg pos]; linarith [show 0<radius by norm_num]
  have cap := (summable_prod_of_nonneg (f:=fun t : ℕ×ℕ => ‖entry w t.1 t.2‖)
    (fun _ => norm_nonneg _)).mp (absolute_double w pos cold)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ cap.2
  intro n
  rw [←(row_sum w n hw).tsum_eq]
  exact norm_tsum_le_tsum_norm (cap.1 n)
def major (n : ℕ) : ℝ := 16*((n:ℝ)+2)^2*(3/8:ℝ)^n
theorem major_succ (n : ℕ) (lo : 2≤n) : major (n+1)≤major n*(3/5) := by
  have hn : (2:ℝ)≤n := by exact_mod_cast lo
  unfold major
  simp only [Nat.cast_succ,pow_succ (3/8:ℝ)]
  have poly : 16*((n:ℝ)+1+2)^2*(3/8)≤16*((n:ℝ)+2)^2*(3/5) := by
    nlinarith only [sq_nonneg ((n:ℝ)-2),hn]
  linarith only [mul_le_mul_of_nonneg_right poly (pow_nonneg (by norm_num : (0:ℝ)≤3/8) n)]
theorem length_tail (w : ℝ) (pos : 0≤w) (cold : w≤radius/2) (N : ℕ) (lo : 2≤N) :
    ∑' j : ℕ,‖evaluated w (N+j)‖≤40*((N:ℝ)+2)^2*(3/8:ℝ)^N := by
  have hw : |w|≤radius := by rw [abs_of_nonneg pos]; linarith [show 0<radius by norm_num]
  have cap := (summable_prod_of_nonneg (f:=fun t : ℕ×ℕ => ‖entry w t.1 t.2‖)
    (fun _ => norm_nonneg _)).mp (absolute_double w pos cold)
  have row (n : ℕ) : ‖evaluated w n‖≤major n := by
    rw [←(row_sum w n hw).tsum_eq]
    apply (norm_tsum_le_tsum_norm (cap.1 n)).trans
    simpa only [allowance,constant,major,show (10+6:ℝ)=16 by norm_num,show (6/16:ℝ)=3/8 by norm_num] using bound_row w n pos cold
  have series (j : ℕ) : major (N+j)≤major N*(3/5:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [←Nat.add_assoc,pow_succ,←mul_assoc]
      exact (major_succ (N+j) (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/5) (by norm_num)
  have ss : Summable (fun j : ℕ => ‖evaluated w (N+j)‖) := by
    simpa only [add_comm N] using (summable_nat_add_iff (f:=fun n => ‖evaluated w n‖) N).mpr (absolute_rows w pos cold)
  apply (tsum_le_tsum (fun j => (row _).trans (series j)) ss (h.mul_left (major N))).trans
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  unfold major
  ring_nf
  exact le_rfl
theorem sum_coeff (w : ℝ) (pos : 0≤w) (cold : w≤radius/2) :
    Summable (fun k : ℕ => coefficient k*w^k) := by
  have h := (absolute_double w pos cold).prod_symm
  have cap := (summable_prod_of_nonneg (f:=fun t : ℕ×ℕ => ‖entry w t.2 t.1‖)
    (fun _ => norm_nonneg _)).mp h
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ cap.2
  intro k
  rw [←columns]
  exact norm_tsum_le_tsum_norm (cap.1 k)
theorem residual (w : ℝ) (hw : 0<w) (cold : w≤radius/2) :
    HasSum (fun k : ℕ => CycleSector132.rest k*w^k)
      ((∑' k : ℕ,BranchSectors132.rest k*w^k)-∑' n : ℕ,evaluated w n) := by
  have eqn (k : ℕ) : CycleSector132.rest k=BranchSectors132.rest k-coefficient k := by
    rw [CycleSector132.split]; unfold coefficient c; ring
  rw [real_germ w hw.le cold]
  simpa only [eqn,sub_mul] using (BranchReal132.remainder w hw cold).summable.hasSum.sub (sum_coeff w hw.le cold).hasSum
theorem physical (K : ℝ) (cold : Real.exp (-2*K)≤radius/2) :
    let w:=Real.exp (-2*K)
    3*(1-FreeState105.correlation K 1)=
      2*w*deriv (fun z => Real.log (WalkProductDerivative131.product z)) w+
      8*TreeEnergy132.formula w (TreeRealRatio132.portLimit w)+
      (∑' n : ℕ,evaluated w n)+∑' k : ℕ,CycleSector132.rest k*w^k := by
  dsimp only
  rw [(residual _ (Real.exp_pos _) cold).tsum_eq]
  have eqn := BranchReal132.physical K cold
  dsimp only at eqn
  linarith only [eqn]

#print axioms physical
#print axioms absolute_double
end
end RingGerm132
