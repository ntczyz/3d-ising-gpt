import Stencil20_131
import BrickTwenty131
import BulkJet131

namespace Jet20_131
open Stencil20_131 JetDisk130 RectGas130
open scoped BigOperators
noncomputable section

def defect (k : ℕ) : ℤ :=
  match k with
  | 16 => -352
  | 18 => 1252
  | 20 => -3740
  | _ => Fourteen131.defect k

theorem true_21 (k : ℕ) (hk : k≤21) : CubicBranch130.coeff k=defect k := by
  have shape := (extract k hk).trans (ShapeLimit131.bulk k)
  rw [congr_small (g:=fun a b c => (BrickTwenty131.row20 a b c k:ℝ))
    (fun a b c ha hb hc h => BrickTwenty131.verified a b c k ha hb hc h hk)] at shape
  have data : combine (fun a b c => (BrickTwenty131.row20 a b c k:ℝ))=3*(defect k:ℝ) := by
    interval_cases k <;> norm_num [combine,three,six,defect,Fourteen131.defect,BrickTwenty131.row20,
      BrickTable131.row,BrickTwenty131.higher,BrickTable131.bondCount,BrickTable131.pathCount]
  have cast : (CubicBranch130.coeff k:ℝ)=(defect k:ℝ) := by linarith only [data,shape]
  exact_mod_cast cast

def poly {R : Type*} [Ring R] (w : R) := BulkJet131.poly w-352*w^16+1252*w^18-3740*w^20

theorem polynomial (w : ℂ) : (∑ k∈Finset.range 21,(CubicBranch130.coeff k:ℂ)*w^k)=poly w := by
  rw [Finset.sum_congr rfl (g:=fun k => (defect k:ℂ)*w^k)
    (fun k hk => by rw [true_21 k (by have := Finset.mem_range.mp hk; omega)])]
  norm_num [Finset.sum_range_succ,defect,Fourteen131.defect,poly,BulkJet131.poly]
  ring

theorem complex_error (w : ℂ) (hw : ‖w‖≤radius) :
    ‖(∑' k : ℕ,(CubicBranch130.coeff k:ℂ)*w^k)-poly w‖≤(‖w‖/radius)^22*(2/25) := by
  have rem := BulkParity131.even_cutoff w hw 10
  change ‖_-(∑ k∈Finset.range 21,(CubicBranch130.coeff k:ℂ)*w^k)‖≤_ at rem
  rwa [polynomial] at rem

theorem physical_error (K : ℝ) (hw : Real.exp (-2*K)<radius) :
    |FreeState105.correlation K 1-(1-poly (Real.exp (-2*K)))| ≤
      (Real.exp (-2*K)/radius)^22*(2/25) := by
  let w := Real.exp (-2*K)
  have hwpos : 0≤w := (Real.exp_pos _).le
  have hc : ‖(w:ℂ)‖=w := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hwpos]
  have rem := complex_error (w:ℂ) (by rw [hc]; exact hw.le)
  rw [hc] at rem
  have z : (∑' k : ℕ,(CubicBranch130.coeff k:ℂ)*(w:ℂ)^k)-poly (w:ℂ) =
      ((∑' k : ℕ,(CubicBranch130.coeff k:ℝ)*w^k)-poly w:ℝ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_tsum]
    push_cast [poly,BulkJet131.poly]
    rfl
  rw [z,Complex.norm_real,Real.norm_eq_abs] at rem
  rw [CubicBranch130.cubic_ising _ hw]
  change |(1- _)-(1-poly w)|≤_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact rem

end
end Jet20_131
