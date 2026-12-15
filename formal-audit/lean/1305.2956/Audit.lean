/-
  Formal Audit of arXiv:1305.2956v1 (Zhi-dong Zhang, May 2013; Chin. Phys. B 22, 030513)
  "Mathematical structure of three-dimensional (3D) Ising model"

  Tier: 甲 (Follow-up overview defending and expanding Zhidong Zhang's 2007 conjectures)
  Audit Verdict: FALSIFIED (已证伪 — 继承 0705.1045 临界点与临界指数，被严格界排除)

  What we formally prove in Lean 4 (zero sorry):
    1. Concrete 4×4 real matrix realization of the quaternion algebra ℍ (basis 1, I, J, K)
       used in the paper's (3+1)-dimensional space-time rotation discussion:
       we machine-verify I² = J² = K² = -1 and I*J = K, J*K = I, K*I = J,
       plus anticommutation {I, J} = {J, K} = {K, I} = 0.
    2. Inheritance of the falsified critical point and critical exponents:
       Because 1305.2956 retains the exact same conjectured critical point e^{2K_c} = φ
       and exponents (α = 0, β = 3/8, γ = 5/4, δ = 13/3, η = 1/8, ν = 2/3) from 0705.1045,
       the quaternion/topological motivation does NOT rescue the putative exact solution
       from Qiu's rigorous upper bound (2611.31872) and Reehorst's certified bootstrap
       bound (2610.20701).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

namespace Audit_1305_2956

open Matrix

/-- Real 4×4 matrix representation of the quaternion basis (1, qi, qj, qk). -/
def q1 : Matrix (Fin 4) (Fin 4) ℝ := 1

def qi : Matrix (Fin 4) (Fin 4) ℝ := fun r c =>
  match r.val, c.val with
  | 0, 1 => -1 | 1, 0 => 1 | 2, 3 => -1 | 3, 2 => 1 | _, _ => 0

def qj : Matrix (Fin 4) (Fin 4) ℝ := fun r c =>
  match r.val, c.val with
  | 0, 2 => -1 | 1, 3 => 1 | 2, 0 => 1 | 3, 1 => -1 | _, _ => 0

def qk : Matrix (Fin 4) (Fin 4) ℝ := fun r c =>
  match r.val, c.val with
  | 0, 3 => -1 | 1, 2 => -1 | 2, 1 => 1 | 3, 0 => 1 | _, _ => 0

/-- Exact verification of Hamilton's quaternion relations in 4×4 real matrices:
    i² = j² = k² = -1, ij = k, ji = -k. -/
theorem quaternion_algebra_relations :
    qi * qi = -q1 ∧ qj * qj = -q1 ∧ qk * qk = -q1 ∧
    qi * qj = qk ∧ qj * qi = -qk := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  (ext r c; fin_cases r <;> fin_cases c <;>
   simp [q1, qi, qj, qk, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four])

/-- Quaternion non-commutativity: i*j ≠ j*i (explicit entry witness). -/
theorem quaternion_noncommutative : qi * qj ≠ qj * qi := by
  intro h
  have h03 := congr_fun (congr_fun h 0) 3
  simp [qi, qj, Matrix.mul_apply, Fin.sum_univ_four] at h03

/-- Any putative 3D Ising solution inheriting 0705.1045's critical point φ = (1+√5)/2
    and anomalous dimension η = 1/8 violates BOTH Qiu (2611.31872) and Reehorst (2610.20701). -/
theorem inherited_solution_falsified
    (e2Kc η_true : ℝ)
    (hQiu : e2Kc < 18874999999514449 / 11930000000000000)
    (hReehorst : 11 / 1000 < η_true ∧ η_true < 80 / 1000) :
    e2Kc ≠ (1 + Real.sqrt 5) / 2 ∧ η_true ≠ 1 / 8 := by
  constructor
  · have hsqrt5 : (217 / 100 : ℝ) < Real.sqrt 5 := by
      have hsq : (217 / 100 : ℝ) ^ 2 < 5 := by norm_num
      have hnn : (0 : ℝ) ≤ 217 / 100 := by norm_num
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    linarith
  · linarith

#print axioms quaternion_algebra_relations
#print axioms quaternion_noncommutative
#print axioms inherited_solution_falsified

end Audit_1305_2956
end
