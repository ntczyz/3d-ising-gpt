import WalkEnergy131
import WalkConvergence131
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace WalkProductDerivative131
open WalkConvergence131 WalkEnergy131
open scoped BigOperators
open Filter
noncomputable section

def energyTerm (w : ℝ) (n : Nat) := (3:ℝ)^(n+1)*shiftGain w n
def major (n : Nat) := 168*((n:ℝ)+1)*(4/9:ℝ)^n
def logTail (w : ℝ) := ∑' n : Nat,term w n
def product (w : ℝ) := q w 1*Real.exp (logTail w)
def energy (w : ℝ) := 2*mean w 1 + ∑' n : Nat,energyTerm w n

theorem major_sum : Summable major := by
  have g := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤4/9) (by norm_num)
  have p := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(4/9:ℝ)) (by norm_num [Real.norm_eq_abs])
  simp only [pow_one] at p
  exact ((p.add g).mul_left 168).congr (fun n => by simp [major]; ring)

theorem term_deriv (w : ℝ) (n : Nat) (hw : 0<w) (w1 : w≤1) :
    HasDerivAt (fun x => term x n) (energyTerm w n/(2*w)) w := by
  have fq : f w n≠0 := by linarith only [(bounds w n hw w1).2.2]
  have derivative := ((derivative_factor w n hw).log fq).const_mul ((3:ℝ)^(n+1))
  convert derivative using 1
  rw [energyTerm,gain_eq w n hw]
  field_simp [hw.ne',fq]
  ring

theorem tail_deriv (w : ℝ) (hw : 0<w) (w1 : w<1) :
    HasDerivAt logTail ((∑' n : Nat,energyTerm w n)/(2*w)) w := by
  let t := Set.Ioo (w/2) 1
  have inside : w∈t := ⟨by linarith,w1⟩
  have a : Summable (fun n => term w n) := by simpa using (tail w 0 hw.le w1.le).1
  have bound (n : Nat) (y : ℝ) (hy : y∈t) :
      ‖energyTerm y n/(2*y)‖≤major n/w := by
    have lo := hy.1
    have pos : 0<y := by linarith
    have non : 0≤major n := by unfold major; positivity
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0<2*y)]
    exact (div_le_div_of_nonneg_right (uniform y n pos hy.2.le) (by positivity)).trans
      (div_le_div_of_nonneg_left non hw (by linarith only [lo]))
  rw [←tsum_div_const]
  apply hasDerivAt_tsum_of_isPreconnected (g:=fun n y => term y n) (g':=fun n y => energyTerm y n/(2*y))
    (major_sum.div_const w) isOpen_Ioo isPreconnected_Ioo _ bound inside a inside
  intro n y hy
  have lo := hy.1
  exact term_deriv y n (by linarith) hy.2.le

theorem infinite_product (w : ℝ) (hw : 0≤w) (w1 : w≤1) :
    product w=q w 1*∏' n : Nat,(f w n)^(3^(n+1):Nat) := by
  have h := (product_tail w 0 hw w1).tprod_eq
  simp only [Nat.zero_add] at h
  rw [product,logTail,h]

theorem log_product (w : ℝ) (hw : 0<w) (w1 : w<1) :
    HasDerivAt (fun x => Real.log (product x)) (energy w/(2*w)) w := by
  have q0 : q w 1≠0 := by linarith only [q_one_le w 1 hw.le]
  have pos : product w≠0 := mul_ne_zero q0 (Real.exp_pos _).ne'
  have h := (((q_diff w 1 hw).mul (tail_deriv w hw w1).exp).log pos)
  convert h using 1
  unfold energy mean
  field_simp [q0,hw.ne',(Real.exp_pos (logTail w)).ne']
  ring

theorem physical_energy (w : ℝ) (hw : 0<w) (w1 : w<1) :
    2*w*deriv (fun x => Real.log (product x)) w = energy w := by
  rw [(log_product w hw w1).deriv]
  field_simp [hw.ne']

#print axioms physical_energy
end
end WalkProductDerivative131
