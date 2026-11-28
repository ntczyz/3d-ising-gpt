import BesselPole105
import PoleRank105
namespace BesselEntire105
open Filter BigOperators
open scoped Topology ENNReal
noncomputable section
def coeff : FormalMultilinearSeries ℂ ℂ ℂ := fun n =>
  ((n.factorial:ℂ)^2)⁻¹ • ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ
def B (z : ℂ) := (coeff.sum (z^2))^2
theorem normCoeff (n : ℕ) : ‖coeff n‖=((n.factorial:ℝ)^2)⁻¹ := by
  unfold coeff
  rw [norm_smul (((n.factorial:ℂ)^2)⁻¹) (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ),norm_inv,norm_pow,Complex.norm_eq_abs,Complex.abs_natCast,ContinuousMultilinearMap.norm_mkPiAlgebraFin (Ei:=fun _ => ℂ),mul_one]
theorem radius : coeff.radius=⊤ := by
  apply coeff.radius_eq_top_of_summable_norm
  intro r
  convert BesselPole105.summ (r:ℝ) using 1
  funext n; rw [normCoeff]; unfold BesselPole105.term; ring
theorem an (z : ℂ) : AnalyticAt ℂ B z := by
  have h := coeff.hasFPowerSeriesOnBall (by rw [radius]; exact ENNReal.zero_lt_top)
  have a : AnalyticAt ℂ coeff.sum (z^2) := h.analyticAt_of_mem (by simp [radius,edist_lt_top])
  have c : AnalyticAt ℂ (fun w : ℂ => coeff.sum (w^2)) z := AnalyticAt.comp (f:=fun w : ℂ => w^2) a ((analyticAt_id ℂ z).pow 2)
  exact c.pow 2
theorem ofReal (x : ℝ) : coeff.sum (x:ℂ)=(BesselPole105.b x:ℂ) := by
  rw [BesselPole105.b,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp [coeff,ContinuousMultilinearMap.mkPiAlgebraFin_apply,BesselPole105.term,div_eq_mul_inv,mul_comm]

theorem realValue (x : ℝ) : B (x:ℂ)=(RealGram104.value x:ℂ) := by
  unfold B
  rw [←Complex.ofReal_pow,ofReal,←Complex.ofReal_pow]
  congr 2
  unfold BesselPole105.b
  apply tsum_congr
  intro n
  unfold BesselPole105.term CutBessel104.atom
  rw [div_pow,←pow_mul,←pow_mul,Nat.mul_comm 2 n]

theorem zero : ∃ z : ℂ,B z=0 := by
  obtain ⟨x,hx,h⟩ := BesselPole105.root
  let z : ℂ := (Real.sqrt (-x):ℂ)*Complex.I
  have sq : z^2=(x:ℂ) := by
    dsimp [z]; rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow,Real.sq_sqrt (by linarith [hx.2])]
    push_cast; ring
  exact ⟨z,by simp [B,sq,ofReal,h]⟩
end
end BesselEntire105
#print axioms BesselEntire105.zero
