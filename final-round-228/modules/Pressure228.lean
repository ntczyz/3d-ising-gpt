import Infinite228
import Physical228
import Coupling228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

/-- Arithmetic series with finite lattice coefficients, in physical variables. -/
def pressure (K h:ℝ) :=
  3*K+log (2*cosh h)-∑' j,term (table (exp (-2*K))) (1/cosh h^2) j

def truncation (K h:ℝ) (N:ℕ) :=
  3*K+log (2*cosh h)-partialSum (table (exp (-2*K))) (1/cosh h^2) N

/-- L+3 runs through every allowed side of the periodic simple cubic lattice. -/
theorem pressureLimit (K h:ℝ) (k:0≤K) :
    Tendsto (fun L:ℕ=>log (cubicZ (L+3) K h)/((L:ℝ)+3)^3) atTop (𝓝 (pressure K h)) := by
  have u := tempRange K k
  have v := tempRange _ (abs_nonneg h)
  have a := (cubicGas _ _ u.1 u.2 (fugRange _ v)).const_add (3*K+|h|)
  have l (L:ℕ) : ((L:ℝ)+3)^3=(Fintype.card (Tor (L+3)):ℝ) := by
    rw [torCount]
    push_cast
    rfl
  have z := realChange h
  rw [fugInv _ v,z.1] at a
  simp_rw [l,realPressure]
  unfold pressure
  rw [←z.2]
  convert a using 2
  ring

theorem pressureSum (K h:ℝ) (k:0≤K) :
    Summable (fun n=>‖term (table (exp (-2*K))) (1/cosh h^2) n‖) := by
  have u := tempRange K k
  exact summable_norm_iff.mpr (momentSeries _ _ (boundedTable _ u.1 u.2) (waveRange h))

theorem pressureError (K h:ℝ) (k:0≤K) (N:ℕ) (n:0<N) :
    0≤truncation K h N-pressure K h ∧
    truncation K h N-pressure K h ≤ (1/cosh h^2)^(N+1)/√(N:ℝ) := by
  have u := tempRange K k
  unfold truncation pressure
  rw [sub_sub_sub_cancel_left]
  exact tailEstimate _ _ (boundedTable _ u.1 u.2) (waveRange h) N n

theorem zeroError (K:ℝ) (k:0≤K) (N:ℕ) (n:0<N) :
    0≤truncation K 0 N-pressure K 0 ∧ truncation K 0 N-pressure K 0 ≤ 1/√(N:ℝ) := by
  simpa only [cosh_zero,one_pow,div_one] using pressureError K 0 k N n

#check pressureLimit
#check pressureSum
#check pressureError
#check zeroError
#print axioms pressureLimit
#print axioms pressureSum
#print axioms pressureError
#print axioms zeroError

end Audit228
end
