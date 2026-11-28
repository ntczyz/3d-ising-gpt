import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace TiltedElimination
open scoped BigOperators

section Cutset
variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]

/-- The uncut transfer weight on a doubled section. Each half supplies an
internal weight and reads the old exposed boundary of the opposite half. -/
def doubledWeight (label : S → B) (core : S → S → ℝ) (seam : B → S → ℝ)
    (x y u v : S) : ℝ :=
  core x u * core y v * seam (label y) u * seam (label x) v

/-- A half kernel projected to rows with the indicated boundary label. -/
def projected (label : S → B) (core : S → S → ℝ) (seam : B → S → ℝ)
    (i j : B) (x u : S) : ℝ :=
  if i = label x then core x u * seam j u else 0

theorem block_action (label : S → B) (core : S → S → ℝ) (seam : B → S → ℝ)
    (w : S → S → ℝ) (x y : S) :
    (∑ u, ∑ v, doubledWeight label core seam x y u v * w u v) =
    ∑ i : B, ∑ j : B, ∑ u : S, ∑ v : S,
      projected label core seam i j x u * w u v * projected label core seam j i y v := by
  classical
  have entry (u v : S) :
      doubledWeight label core seam x y u v * w u v =
        (core x u * seam (label y) u) * w u v * (core y v * seam (label x) v) := by
    unfold doubledWeight
    ring
  simp_rw [entry]
  simp [projected, ite_mul, mul_ite, Finset.sum_ite_irrel]

end Cutset

section Horner
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Constant coefficient first; the empty tail is the monic leading term. -/
def scalarHorner (r : ℝ) : List ℝ → ℝ
  | [] => 1
  | c :: cs => c + r * scalarHorner r cs

def vectorHorner (T : V → V) (seed : V) : List ℝ → V
  | [] => seed
  | c :: cs => c • seed + T (vectorHorner T seed cs)

theorem readHorner (T : V → V) (ell : V →ₗ[ℝ] ℝ) (r : ℝ)
    (left : ∀ z, ell (T z) = r * ell z) (seed : V) (cs : List ℝ) :
    ell (vectorHorner T seed cs) = scalarHorner r cs * ell seed := by
  induction cs with
  | nil => simp [vectorHorner, scalarHorner]
  | cons c cs ih =>
    simp only [vectorHorner, scalarHorner, map_add, map_smul, smul_eq_mul, left, ih]
    ring

theorem certified_root (T : V → V) (ell : V →ₗ[ℝ] ℝ) (r : ℝ)
    (left : ∀ z, ell (T z) = r * ell z) (seed : V) (hpos : 0 < ell seed)
    (cs : List ℝ) (certificate : vectorHorner T seed cs = 0) :
    scalarHorner r cs = 0 := by
  have h := readHorner T ell r left seed cs
  rw [certificate, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (ne_of_gt hpos)

end Horner
#print axioms block_action
#print axioms certified_root
end TiltedElimination
