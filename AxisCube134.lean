import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Rat.Cast.Defs

/-! Free (n+1)^3 simple cubic box. One copy of Edge lists exactly the
positive x-bonds; y- and z-bonds are its coordinate rotations. -/
namespace AxisCube134
open scoped BigOperators

abbrev Site (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin (n+1)
abbrev Edge (n : ℕ) := Fin n × Fin (n+1) × Fin (n+1)
abbrev Spin (n : ℕ) := Site n → Bool

def tail {n : ℕ} (e : Edge n) : Site n := (e.1.castSucc, e.2)
def head {n : ℕ} (e : Edge n) : Site n := (e.1.succ, e.2)
def turn {n : ℕ} (v : Site n) : Site n := (v.2.2, v.1, v.2.1)
def shift {n : ℕ} (s : Spin n) : Spin n := fun v => s (turn v)

private def rotate (n : ℕ) : Equiv.Perm (Spin n) :=
  ⟨shift, fun s => shift (shift s), fun _ => rfl, fun _ => rfl⟩

variable {R : Type*} [CommSemiring R]

def xBonds {n : ℕ} (w : Bool → Bool → R) (s : Spin n) : R :=
  ∏ e : Edge n, w (s (tail e)) (s (head e))

def partition (n : ℕ) (wx wy wz : Bool → Bool → R) : R :=
  ∑ s : Spin n, xBonds wx s * xBonds wy (shift s) * xBonds wz (shift (shift s))

/-- Independent weights may be Boltzmann factors or normalized polynomials.
The spin sum ranges over all configurations, including its global spin flip. -/
theorem partition_cycle (n : ℕ) (wx wy wz : Bool → Bool → R) :
    partition n wx wy wz = partition n wy wz wx := by
  let term := fun s : Spin n => xBonds wy s * xBonds wz (shift s) * xBonds wx (shift (shift s))
  calc
    _ = ∑ s : Spin n, term (rotate n s) := by
      unfold partition
      apply Finset.sum_congr rfl
      intro s _
      change xBonds wx s * xBonds wy (shift s) * xBonds wz (shift (shift s)) =
        xBonds wy (shift s) * xBonds wz (shift (shift s)) * xBonds wx s
      ac_rfl
    _ = _ := Equiv.sum_comp (rotate n) term

def highBond [Neg R] (x : R) (u v : Bool) : R :=
  if u=v then 1+x else 1+(-x)

/-- Zero-field high-temperature spin polynomial, with the known cosh factors
omitted. For the conventional even-subgraph unit one further divides by 2^|V|. -/
theorem high_cycle [CommRing S] (n : ℕ) (x y z : S) :
    partition n (highBond x) (highBond y) (highBond z) =
    partition n (highBond y) (highBond z) (highBond x) :=
  partition_cycle n _ _ _

#print axioms partition_cycle
#print axioms high_cycle

noncomputable section
abbrev Poly := MvPolynomial (Fin 3) ℚ
def nextAxis (i : Fin 3) := i+1
def cubePoly (n : ℕ) : Poly :=
  partition n (highBond (MvPolynomial.X 0)) (highBond (MvPolynomial.X 1))
    (highBond (MvPolynomial.X 2))

private theorem map_highBond (p : Poly) (a b : Bool) :
    MvPolynomial.rename nextAxis (highBond p a b) =
      highBond (MvPolynomial.rename nextAxis p) a b := by
  by_cases a=b <;> simp [highBond, *]

theorem cubePoly_fixed (n : ℕ) :
    MvPolynomial.rename nextAxis (cubePoly n) = cubePoly n := by
  have rx (i : Fin 3) : MvPolynomial.rename nextAxis (MvPolynomial.X i : Poly) =
      MvPolynomial.X (nextAxis i) := MvPolynomial.rename_X _ _
  have ax0 : nextAxis 0 = 1 := by decide
  have ax1 : nextAxis 1 = 2 := by decide
  have ax2 : nextAxis 2 = 0 := by decide
  unfold cubePoly
  conv_lhs => simp only [partition, xBonds, map_sum, map_mul, map_prod, map_highBond,
    rx, ax0, ax1, ax2]
  exact (high_cycle n (MvPolynomial.X 0 : Poly) (MvPolynomial.X 1)
    (MvPolynomial.X 2)).symm

def normalize (n : ℕ) : Poly :=
  MvPolynomial.C ((2:ℚ)^((n+1)^3))⁻¹ * cubePoly n

def truncLog (n order : ℕ) : Poly :=
  ∑ k ∈ Finset.range order, MvPolynomial.C ((-1:ℚ)^k / (k+1)) * (normalize n-1)^(k+1)

theorem truncLog_fixed (n order : ℕ) :
    MvPolynomial.rename nextAxis (truncLog n order) = truncLog n order := by
  simp [truncLog, normalize, cubePoly_fixed]

theorem logCoeff_cycle (n order : ℕ) (d : Fin 3 →₀ ℕ) :
    (truncLog n order).coeff (d.mapDomain nextAxis) = (truncLog n order).coeff d := by
  have inj : Function.Injective nextAxis := fun _ _ h => add_right_cancel h
  have h := MvPolynomial.coeff_rename_mapDomain nextAxis inj (truncLog n order) d
  rwa [truncLog_fixed] at h

def multiIndex (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

/-- Squared-activity coefficients in the orientation of AxisFold134.recover. -/
def shellCoeff (n order a b c : ℕ) : ℚ :=
  (truncLog n order).coeff (multiIndex (2*a) (2*b) (2*c))

theorem shellCoeff_cycle (n order a b c : ℕ) :
    shellCoeff n order a b c = shellCoeff n order b c a := by
  have eqn : (multiIndex (2*b) (2*c) (2*a)).mapDomain nextAxis =
      multiIndex (2*a) (2*b) (2*c) := by
    simp only [multiIndex, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      show nextAxis 0=1 by decide, show nextAxis 1=2 by decide, show nextAxis 2=0 by decide]
    ac_rfl
  have h := logCoeff_cycle n order (multiIndex (2*b) (2*c) (2*a))
  rwa [eqn] at h

#print axioms cubePoly_fixed
#print axioms logCoeff_cycle
#print axioms shellCoeff_cycle
end
end AxisCube134
