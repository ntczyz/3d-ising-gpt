import CubicFirst130
import Mathlib.Analysis.NormedSpace.FiniteDimension

namespace GermPoly130
open scoped BigOperators Topology
open PowerSeries Filter
noncomputable section

def Represents (z : ℂ) (A : PowerSeries ℂ) (v : ℂ) : Prop :=
  HasSum (fun n => coeff ℂ n A*z^n) v

theorem add {z x y : ℂ} {A B : PowerSeries ℂ}
    (ha : Represents z A x) (hb : Represents z B y) : Represents z (A+B) (x+y) := by
  simpa [Represents,add_mul] using ha.add hb

theorem neg {z x : ℂ} {A : PowerSeries ℂ} (ha : Represents z A x) :
    Represents z (-A) (-x) := by
  simpa [Represents] using ha.neg

theorem mul {z x y : ℂ} {A B : PowerSeries ℂ}
    (ha : Represents z A x) (hb : Represents z B y) : Represents z (A*B) (x*y) := by
  have hA := ha.summable.norm
  have hB := hb.summable.norm
  let a := fun n => coeff ℂ n A*z^n
  let b := fun n => coeff ℂ n B*z^n
  have h : HasSum (fun n => ∑ k∈Finset.antidiagonal n,a k.1*b k.2) (x*y) := by
    rw [←ha.tsum_eq,←hb.tsum_eq,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hA hB]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hA hB).of_norm.hasSum
  apply h.congr_fun
  intro n
  rw [coeff_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  dsimp only [a,b]
  rw [←Finset.mem_antidiagonal.mp hp,pow_add]
  ring

theorem monomial (z v : ℂ) (j : ℕ) : Represents z (C ℂ v*X^j) (v*z^j) := by
  apply (hasSum_ite_eq j (v*z^j)).congr_fun
  intro n
  rw [coeff_C_mul_X_pow]
  by_cases h : n=j <;> simp [h]

theorem scalar (z v : ℂ) : Represents z (C ℂ v) v := by simpa using monomial z v 0

theorem powerX (z : ℂ) (n : ℕ) : Represents z (X^n) (z^n) := by simpa using monomial z 1 n

theorem power {z v : ℂ} {A : PowerSeries ℂ} (h : Represents z A v) (n : ℕ) :
    Represents z (A^n) (v^n) := by
  induction n with
  | zero => simpa using scalar z 1
  | succ n ih => simpa only [pow_succ] using mul ih h

theorem finite {I : Type*} (E : Finset I) (z : ℂ) (A : I → PowerSeries ℂ) (f : I → ℂ)
    (h : ∀ i∈E,Represents z (A i) (f i)) : Represents z (∑ i∈E,A i) (∑ i∈E,f i) := by
  classical
  induction E using Finset.induction_on with
  | empty => simpa using scalar z 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem polynomial (z v : ℂ) (A : PowerSeries ℂ) (h : Represents z A v) (p : Polynomial ℂ) :
    Represents z (p.eval₂ (C ℂ) A) (p.eval v) := by
  rw [Polynomial.eval₂_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact finite _ _ _ _ fun j _ => mul (scalar z (p.coeff j)) (power h j)

def correlation (z : ℂ) : ℂ := 1-∑' k : ℕ,(CubicBranch130.coeff k:ℂ)*z^k

theorem true_series (z : ℂ) (hz : ‖z‖≤JetDisk130.radius) :
    Represents z (1-CubicFirst130.D) (correlation z) := by
  have h : Represents z CubicFirst130.D (∑' k : ℕ,(CubicBranch130.coeff k:ℂ)*z^k) := by
    simpa [Represents,CubicFirst130.D] using (CubicBranch130.absolute_complex z hz).of_norm.hasSum
  simpa only [map_one,←sub_eq_add_neg,correlation] using add (scalar z 1) (neg h)

theorem formal_zero (A : PowerSeries ℂ) (h : ∀ᶠ z in 𝓝 (0:ℂ),Represents z A 0) : A=0 := by
  let p := Holomorphic130.multilinear (fun n => coeff ℂ n A)
  have co (n : ℕ) : p.coeff n=coeff ℂ n A := by
    simp [p,FormalMultilinearSeries.coeff,Holomorphic130.multilinear]
  have gives : HasFPowerSeriesAt (fun _ : ℂ => (0:ℂ)) p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h] with z hz
    simpa only [Represents,co,smul_eq_mul,mul_comm] using hz
  have zeroP := gives.eq_zero
  apply PowerSeries.ext
  intro n
  rw [map_zero,←co,zeroP]
  rfl

def substituted (B : Fin 6 → Polynomial ℂ) : PowerSeries ℂ :=
  ∑ i : Fin 6, X^i.val*(B i).eval₂ (C ℂ) (1-CubicFirst130.D)

theorem analytic_to_formal (B : Fin 6 → Polynomial ℂ)
    (h : ∀ᶠ z in 𝓝 (0:ℂ),(∑ i : Fin 6,z^i.val*(B i).eval (correlation z))=0) :
    substituted B=0 := by
  apply formal_zero
  have small : ∀ᶠ z in 𝓝 (0:ℂ),‖z‖<JetDisk130.radius := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : 0<JetDisk130.radius)] with z hz
    simpa only [Metric.mem_ball,dist_zero_right] using hz
  filter_upwards [h,small] with z eq hz
  rw [←eq]
  exact finite Finset.univ _ _ _ fun i _ =>
    mul (powerX z i.val) (polynomial _ _ _ (true_series z hz.le) (B i))

theorem germ_no_relation (B : Fin 6 → Polynomial ℂ)
    (h : ∀ᶠ z in 𝓝 (0:ℂ),(∑ i : Fin 6,z^i.val*(B i).eval (correlation z))=0) :
    ∀ i,B i=0 := CubicFirst130.correlation_polynomials B (analytic_to_formal B h)

theorem disk_no_relation (B : Fin 6 → Polynomial ℂ) (r : ℝ) (hr : 0<r)
    (h : ∀ z : ℂ,‖z‖<r → (∑ i : Fin 6,z^i.val*(B i).eval (correlation z))=0) :
    ∀ i,B i=0 := by
  apply germ_no_relation
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz
  exact h z (by simpa only [Metric.mem_ball,dist_zero_right] using hz)

end
end GermPoly130
