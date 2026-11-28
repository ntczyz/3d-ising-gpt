import Jet20_131
import BrickValues131
import BrickTwentyEight131

namespace UnionJet131
open scoped BigOperators
open JetDisk130
noncomputable section

def defect (k : Nat) : ℤ :=
  if k≤21 then Jet20_131.defect k else
    match k with
    | 22 => 12452
    | 24 => -39388
    | 26 => 129740
    | 28 => -420644
    | _ => 0

theorem through29 (k : Nat) (h : k≤29) : CubicBranch130.coeff k=defect k := by
  by_cases low : k≤21
  · rw [defect,if_pos low,Jet20_131.true_21 _ low]
  · rw [defect,if_neg low]
    obtain ⟨_,_,e22,e24⟩ := BrickValues131.physical
    obtain ⟨e26,e28⟩ := BrickTwentyEight131.physical
    have hi : 22≤k := by omega
    interval_cases k <;> first | assumption | exact BulkParity131.odd_coeff _ (by decide)

def poly {R : Type*} [Ring R] (w : R) :=
  Jet20_131.poly w+12452*w^22-39388*w^24+129740*w^26-420644*w^28

theorem polynomial (w : ℂ) :
    (∑ k∈Finset.range 29,(CubicBranch130.coeff k:ℂ)*w^k)=poly w := by
  rw [show 29=21+8 by decide,Finset.sum_range_add,Jet20_131.polynomial]
  have tail (j : Nat) (hj : j∈Finset.range 8) :
      CubicBranch130.coeff (21+j)=defect (21+j) := through29 _ (by have := Finset.mem_range.mp hj; omega)
  rw [Finset.sum_congr rfl (fun j hj => congrArg (fun v : ℤ => (v:ℂ)*w^(21+j)) (tail j hj))]
  norm_num [Finset.sum_range_succ,defect,Jet20_131.defect,Fourteen131.defect,poly]
  ring

theorem complex_error (w : ℂ) (hw : ‖w‖≤radius) :
    ‖(∑' k : Nat,(CubicBranch130.coeff k:ℂ)*w^k)-poly w‖≤(‖w‖/radius)^30*(2/25) := by
  have bound := BulkParity131.even_cutoff w hw 14
  change ‖_-(∑ k∈Finset.range 29,(CubicBranch130.coeff k:ℂ)*w^k)‖≤_ at bound
  rwa [polynomial] at bound

theorem physical_error (K : ℝ) (cold : Real.exp (-2*K)<1/70) :
    |FreeState105.correlation K 1-(1-poly (Real.exp (-2*K)))| ≤
      (70*Real.exp (-2*K))^30*(2/25) := by
  let w := Real.exp (-2*K)
  have pos : 0≤w := (Real.exp_pos _).le
  have normw : ‖(w:ℂ)‖=w := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
  have h := complex_error (w:ℂ) (by rw [normw]; exact cold.le)
  rw [normw] at h
  have real_sum : (∑' k : Nat,(CubicBranch130.coeff k:ℂ)*(w:ℂ)^k)-poly (w:ℂ) =
      ((∑' k : Nat,(CubicBranch130.coeff k:ℝ)*w^k)-poly w:ℝ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_tsum]
    push_cast [poly,Jet20_131.poly,BulkJet131.poly]
    rfl
  rw [real_sum,Complex.norm_real,Real.norm_eq_abs,show w/radius=70*w by unfold radius; ring] at h
  rw [CubicBranch130.cubic_ising K cold]
  change |(1- _)-(1-poly w)|≤_
  rwa [sub_sub_sub_cancel_left,abs_sub_comm]

#print axioms through29
#print axioms polynomial
#print axioms complex_error
#print axioms physical_error

end
end UnionJet131
