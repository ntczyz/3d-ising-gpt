import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

namespace TreeJet132
open Filter
noncomputable section

/-- Convergence of values and first derivatives at a fixed real parameter. -/
structure Converges (u : Nat → ℝ → ℝ) (v : ℝ → ℝ) (w : ℝ) : Prop where
  each : ∀ n,DifferentiableAt ℝ (u n) w
  final : DifferentiableAt ℝ v w
  values : Tendsto (fun n => u n w) atTop (nhds (v w))
  derivatives : Tendsto (fun n => deriv (u n) w) atTop (nhds (deriv v w))

variable {u f : Nat → ℝ → ℝ} {v g : ℝ → ℝ} {w : ℝ}
namespace Converges
theorem fixed (d : DifferentiableAt ℝ v w) : Converges (fun _ => v) v w :=
  ⟨fun _ => d,d,tendsto_const_nhds,tendsto_const_nhds⟩

theorem add (h : Converges u v w) (j : Converges f g w) :
    Converges (fun n z => u n z+f n z) (fun z => v z+g z) w := by
  refine ⟨fun n => (h.each n).add (j.each n),h.final.add j.final,h.values.add j.values,?_⟩
  simp only [deriv_add (h.each _) (j.each _),deriv_add h.final j.final]
  exact h.derivatives.add j.derivatives

theorem mul (h : Converges u v w) (j : Converges f g w) :
    Converges (fun n z => u n z*f n z) (fun z => v z*g z) w := by
  refine ⟨fun n => (h.each n).mul (j.each n),h.final.mul j.final,h.values.mul j.values,?_⟩
  simp only [deriv_mul (h.each _) (j.each _),deriv_mul h.final j.final]
  exact (h.derivatives.mul j.values).add (h.values.mul j.derivatives)

theorem pow (h : Converges u v w) (n : Nat) :
    Converges (fun m z => u m z^n) (fun z => v z^n) w := by
  induction n with
  | zero => simpa only [pow_zero] using fixed (differentiableAt_const (x:=w) (1:ℝ))
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem div (h : Converges u v w) (j : Converges f g w) (non : ∀n,f n w≠0) (nz : g w≠0) :
    Converges (fun n z => u n z/f n z) (fun z => v z/g z) w := by
  refine ⟨fun n => (h.each n).div (j.each n) (non n),h.final.div j.final nz,h.values.div j.values nz,?_⟩
  simp only [deriv_div (h.each _) (j.each _) (non _),deriv_div h.final j.final nz]
  exact ((h.derivatives.mul j.values).sub (h.values.mul j.derivatives)).div (j.values.pow 2) (pow_ne_zero _ nz)

theorem shift (h : Converges u v w) : Converges (fun n => u (n+1)) v w :=
  ⟨fun n => h.each (n+1),h.final,h.values.comp (tendsto_add_atTop_nat 1),h.derivatives.comp (tendsto_add_atTop_nat 1)⟩

theorem congr (h : Converges u v w) (same : ∀n, f n =ᶠ[nhds w] u n) (last : g =ᶠ[nhds w] v) :
    Converges f g w := by
  refine ⟨fun n => ((h.each n).hasDerivAt.congr_of_eventuallyEq (same n)).differentiableAt,
    (h.final.hasDerivAt.congr_of_eventuallyEq last).differentiableAt,?_,?_⟩
  · simpa only [(same _).eq_of_nhds,last.eq_of_nhds] using h.values
  · simpa only [(same _).deriv_eq,last.deriv_eq] using h.derivatives
end Converges

theorem vanishing_powers (r : ℝ → ℝ) (d : DifferentiableAt ℝ r w) (non : 0≤r w) (small : r w<1) :
    Converges (fun n z => r z^n) (fun _ => 0) w := by
  have pw := tendsto_pow_atTop_nhds_zero_of_lt_one non small
  have s := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=r w) (by rwa [Real.norm_eq_abs,abs_of_nonneg non])
  simp only [pow_one] at s
  refine ⟨fun n => d.pow _,differentiableAt_const _,pw,?_⟩
  rw [deriv_const]
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := ((s.tendsto_atTop_zero.add pw).mul_const (deriv r w))
  simp only [zero_add,zero_mul] at h
  convert h using 1
  funext n
  rw [(d.hasDerivAt.pow (n+1)).deriv]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring

end
end TreeJet132
