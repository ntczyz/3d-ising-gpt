import CatalogValue131
import ShapeLimit131
import BulkParity131

namespace BulkJet131
open scoped BigOperators
open JetDisk130 RectGas130 CubicBranch130
noncomputable section

theorem true_14 (k : ℕ) (hk : k≤14) : CubicBranch130.coeff k=Fourteen131.defect k := by
  have left := ShapeLimit131.bulk k
  have right := CatalogValue131.value k hk
  have cast : (CubicBranch130.coeff k:ℝ)=(Fourteen131.defect k:ℝ) := by linarith only [left,right]
  exact_mod_cast cast

def poly {R : Type*} [Ring R] (w : R) := 4*w^6+20*w^10-28*w^12+140*w^14

theorem polynomial (w : ℂ) :
    (∑ k∈Finset.range 15,(CubicBranch130.coeff k:ℂ)*w^k)=poly w := by
  rw [Finset.sum_congr rfl (g:=fun k => (Fourteen131.defect k:ℂ)*w^k)
    (fun k hk => by rw [true_14 k (by have := Finset.mem_range.mp hk; omega)])]
  norm_num [Finset.sum_range_succ,Fourteen131.defect,poly]
  ring

theorem complex_error (w : ℂ) (hw : ‖w‖≤radius) :
    ‖(∑' k : ℕ,(CubicBranch130.coeff k:ℂ)*w^k)-poly w‖≤(‖w‖/radius)^16*(2/25) := by
  have rem := BulkParity131.even_cutoff w hw 7
  change ‖_-(∑ k∈Finset.range 15,(CubicBranch130.coeff k:ℂ)*w^k)‖≤_ at rem
  rwa [polynomial] at rem

theorem physical_error (K : ℝ) (hw : Real.exp (-2*K)<radius) :
    |FreeState105.correlation K 1-(1-poly (Real.exp (-2*K)))| ≤
      (Real.exp (-2*K)/radius)^16*(2/25) := by
  let w := Real.exp (-2*K)
  have hwpos : 0≤w := (Real.exp_pos _).le
  have hc : ‖(w:ℂ)‖=w := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hwpos]
  have rem := complex_error (w:ℂ) (by rw [hc]; exact hw.le)
  rw [hc] at rem
  have z : (∑' k : ℕ,(CubicBranch130.coeff k:ℂ)*(w:ℂ)^k)-poly (w:ℂ) =
      ((∑' k : ℕ,(CubicBranch130.coeff k:ℝ)*w^k)-poly w:ℝ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_tsum]
    push_cast [poly]
    rfl
  rw [z,Complex.norm_real,Real.norm_eq_abs] at rem
  rw [CubicBranch130.cubic_ising _ hw]
  change |(1- _)-(1-poly w)|≤_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact rem

end
end BulkJet131
