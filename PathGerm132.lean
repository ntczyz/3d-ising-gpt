import PathCatalogue132
import RealWalk131

namespace PathGerm132
open scoped BigOperators
open WalkConvergence131 WalkEnergy131 WalkGerm131 DirectedSector131
open Filter
noncomputable section

def multiplicity (n : ℕ) : ℝ := (PathCatalogue132.paths n).card
def factor (n : ℕ) := multiplicity n/(3:ℝ)^n
theorem factor_pos (n : ℕ) : 0≤factor n := by unfold factor multiplicity; positivity
theorem cap (n : ℕ) : factor n≤(2:ℝ)^n := by
  rw [factor,div_le_iff (by positivity : 0<(3:ℝ)^n),←mul_pow]
  rw [show (2:ℝ)*3=6 by norm_num]
  unfold multiplicity
  exact_mod_cast PathCatalogue132.count n
theorem cancel (n : ℕ) : factor n*(3:ℝ)^n=multiplicity n := by
  rw [factor,div_mul_cancel₀ _ (by positivity)]
def series (w : ℝ) := ∑' n : ℕ,factor n*evaluated w n
def piece (w : ℝ) (n k : ℕ) := factor n*entry w n k
def allCoeff (k : ℕ) := ∑ s∈PathCatalogue132.sector k,Orbit131.weight k s

theorem columns (w : ℝ) (k : ℕ) : (∑' n : ℕ,piece w n k)=allCoeff k*w^k := by
  rw [tsum_eq_sum (s:=Finset.range (k+1)) (fun n hn => ?_),allCoeff,PathCatalogue132.column,Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro n _
    rw [piece,entry,←mul_assoc,cancel]
    unfold multiplicity
    rw [DirectedSector131.transfer_term]
    ring
  · have h:=WalkSector131.below n k (by simp only [Finset.mem_range,not_lt] at hn;omega)
    simp [piece,entry,h]

theorem absolute (w : ℝ) (hw : 0≤w) (small : w≤JetDisk130.radius/2) :
    Summable (fun p : ℕ×ℕ => ‖piece w p.1 p.2‖) := by
  have old:= (summable_prod_of_nonneg (fun p : ℕ×ℕ => norm_nonneg (entry w p.1 p.2))).mp
    (WalkGerm131.absolute_double w hw small)
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  simp only [piece,norm_mul,Real.norm_of_nonneg (factor_pos _)]
  constructor
  · intro n; exact (old.1 n).mul_left _
  · simp_rw [tsum_mul_left]
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (factor_pos _) (tsum_nonneg (fun _ => norm_nonneg _)))
      (f:=fun n : ℕ => 12*((n:ℝ)+4)*(3/8:ℝ)^n) _ ?_
    · intro n
      calc
        _ ≤ 2^n*(12*((n:ℝ)+4)*(3/16:ℝ)^n) := mul_le_mul (cap _) (bound_row n w hw small)
          (tsum_nonneg (fun _ => norm_nonneg _)) (by positivity)
        _ = _ := by dsimp only;rw [show (3/8:ℝ)=2*(3/16) by norm_num,mul_pow];ring
    · have g:=(summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/8) (by norm_num)).mul_left (4:ℝ)
      have p:=summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(3/8:ℝ)) (by norm_num [Real.norm_eq_abs])
      convert (p.add g).mul_left (12:ℝ) using 1
      funext n; simp only [pow_one]; ring

theorem germ (w : ℝ) (hw : 0≤w) (small : w≤JetDisk130.radius/2) :
    series w=∑' k : ℕ,allCoeff k*w^k := by
  have low : |w|≤JetDisk130.radius := by rw [abs_of_nonneg hw];linarith [show 0<JetDisk130.radius by norm_num]
  have swap:=tsum_comm (f:=piece w) (absolute w hw small).of_norm
  have row (n : ℕ) : (∑' k : ℕ,piece w n k)=factor n*evaluated w n :=
    ((row_sum w n low).mul_left (factor n)).tsum_eq
  simp_rw [row,columns] at swap
  exact swap.symm

def gain (w : ℝ) (n : ℕ) := multiplicity (n+1)*shiftGain w n
theorem major (w : ℝ) (n : ℕ) (hw : 0<w) (lt : w≤1) :
    |gain w n|≤336*((n:ℝ)+1)*(8/9:ℝ)^n := by
  unfold gain
  rw [←cancel (n+1),mul_assoc,abs_mul,abs_of_nonneg (factor_pos _)]
  calc
    _ ≤ 2^(n+1)*(168*((n:ℝ)+1)*(4/9:ℝ)^n) := mul_le_mul (cap _) (uniform w n hw lt)
      (abs_nonneg _) (by positivity)
    _ = _ := by rw [show (8/9:ℝ)=2*(4/9) by norm_num,mul_pow,pow_succ (2:ℝ)];ring

theorem major_sum : Summable (fun n : ℕ => 336*((n:ℝ)+1)*(8/9:ℝ)^n) := by
  have g:=summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤8/9) (by norm_num)
  have p:=summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(8/9:ℝ)) (by norm_num [Real.norm_eq_abs])
  convert (p.add g).mul_left (336:ℝ) using 1
  funext n;simp only [pow_one];ring

theorem energy (w : ℝ) (hw : 0<w) (lt : w≤1) :
    series w=factor 0*(2*mean w 1)+∑' n : ℕ,gain w n := by
  have next (n : ℕ) : factor (n+1)*evaluated w (n+1)=gain w n := by
    rw [RealWalk131.next w hw,gain,←mul_assoc,cancel]
  have summ := (Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => major w n hw lt) major_sum)
  have s : Summable (gain w) := summ.of_abs
  have all := (summable_nat_add_iff (f:=fun n => factor n*evaluated w n) 1).mp
    (show Summable (fun n => factor (n+1)*evaluated w (n+1)) by simpa only [next] using s)
  rw [series,tsum_eq_zero_add all,RealWalk131.head _ hw.le]
  simp only [next]

#print axioms germ
#print axioms energy
end
end PathGerm132
