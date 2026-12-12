import Balance153
import Bridge153Factor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151 Fold151Rank Disjoint153
open Pauli149 (Mat T plus)
noncomputable section
namespace Bridge153
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "U" => Config I
local notation "W" => Config J

theorem tilt_zero (M : Mat I) (f : U → U → ℝ) : tilt M 0 f = M := by
  ext
  simp [tilt]

theorem path_slope (M : Mat I) (f : U → U → ℝ) (i : U) (w : List U) :
    HasDerivAt (fun s : ℝ => productPath (tilt M s f) i w)
      (productPath M i w * charge f i w) 0 := by
  induction w generalizing i with
  | nil => simpa [charge,productPath] using hasDerivAt_const (0:ℝ) (1:ℝ)
  | cons j w ih =>
    have e : HasDerivAt (fun s : ℝ => tilt M s f i j) (M i j * f i j) 0 := by
      simpa [tilt] using ((((hasDerivAt_id (0:ℝ)).mul_const (f i j)).const_add (1:ℝ)).const_mul (M i j))
    rw [charge,productPath]
    convert e.mul (ih j) using 1
    rw [tilt_zero]
    ring

theorem power_slope (M : Mat I) (f : U → U → ℝ) (y : ℝ) (R : ℕ) (l : List I) (k : ℕ) :
    HasDerivAt (fun s => (test R l (tilt M s f) y)^k)
      (total M y R l k (charge f plus)) 0 := by
  simp_rw [power_sum]
  unfold total law
  apply HasDerivAt.sum
  intro w _
  rw [mul_assoc]
  exact (path_slope M f plus w).const_mul _

theorem test_slope (M : Mat I) (f : U → U → ℝ) (y : ℝ) (R : ℕ) (l : List I) :
    HasDerivAt (fun s => test R l (tilt M s f) y)
      (total M y R l 1 (charge f plus)) 0 := by
  simpa only [pow_one] using power_slope M f y R l 1

theorem test_span (M : Mat I) (y : ℝ) (R : ℕ) (l : List I) :
    HasDerivAt (fun s => test R l (tilt M s (fun _ _ => 1)) y)
      (total M y R l 1 span) 0 := by
  have e : charge (fun _ _ => 1) (plus (I:=I))=span := funext (charge_one _)
  rw [←e]
  exact test_slope M _ y R l

theorem unit_power {g : ℝ → ℝ} {a : ℝ} (p : HasDerivAt g a 0)
    (h : g 0=1) (k : ℕ) :
    HasDerivAt (fun s => g s ^ k) ((k:ℝ)*a) 0 := by
  induction k with
  | zero => simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
  | succ k ih =>
    simp_rw [pow_succ]
    convert ih.mul p using 1
    rw [h,one_pow,Nat.cast_succ]
    ring

theorem total_scale (M : Mat I) (f : U → U → ℝ) (y : ℝ) (R : ℕ)
    (l : List I) (root : test R l M y=1) (k : ℕ) :
    total M y R l k (charge f plus) =
      (k : ℝ) * total M y R l 1 (charge f plus) := by
  have h : test R l (tilt M 0 f) y=1 := by rw [tilt_zero,root]
  exact (power_slope M f y R l k).unique (unit_power (test_slope M f y R l) h k)

theorem average_slope (M : Mat I) (f : U → U → ℝ) (y : ℝ) (R : ℕ)
    (l : List I) (root : test R l M y=1) (m : ℕ) :
    average M y R l m f = deriv (fun s => test R l (tilt M s f) y) 0 /
      deriv (fun s => test R l (tilt M s (fun _ _ => 1)) y) 0 := by
  have e : charge (fun _ _ => 1) (plus (I:=I))=span := funext (charge_one _)
  rw [(test_slope M f y R l).deriv,(test_span M y R l).deriv,average,←e,
    total_scale M f y R l root, total_scale M (fun _ _ => 1) y R l root]
  exact mul_div_mul_left _ _ (by positivity)

#print axioms test_slope
#print axioms test_span
#print axioms total_scale
#print axioms average_slope
end Bridge153
