import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace FK27Windows

-- The number of initial identical characters in an ℓ-window, given the list of
-- remaining run lengths 1..r. The next run supplies any missing ℓ-j letters.
def offsets (r l : Nat) := (List.range r).map (fun j => min (j+1) l)
theorem oneMore (r l : Nat) (h : l≤r+1) :
    offsets (r+1) l=offsets r l++[l] := by
  simp [offsets,List.range_succ,Nat.min_eq_right h]
theorem identicalWindows (k l p : Nat) (h : l≤2*k+1) :
    (offsets (2*k) l).count p+(offsets (2*k+2) l).count p =
    (offsets (2*k+1) l).count p+(offsets (2*k+1) l).count p := by
  rw [oneMore (2*k+1) l (by omega),oneMore (2*k) l h]
  by_cases e : l=p <;> (simp [List.count_append,List.count_cons,e,eq_comm]; try omega)

-- Same right and left eigenvectors for XY and YX force Xv itself to be a
-- Perron vector. Positive-map simplicity is an explicit mathematical input.
theorem overlap {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (X Y : V →ₗ[ℝ] V) (v : V) (r : ℝ) (yx : Y (X v)=r • v)
    (simplicity : ∀ w, X (Y w)=r • w → ∃ k : ℝ, w=k • v) :
    ∃ k : ℝ, X v=k • v := by
  apply simplicity
  rw [yx, map_smul]

-- For the symmetric square root B of the central positive kernel, equality of
-- singular directions would imply the neighbor kernel C has the same eigenvector.
theorem mixedDirection {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B C : V →ₗ[ℝ] V) (v : V) (l r : ℝ) (hl : l≠0)
    (inj : Function.Injective B) (bv : B v=l • v)
    (mixed : B (C (B v))=r • v) : C v=(r/(l*l)) • v := by
  apply inj
  rw [map_smul,bv,smul_smul]
  rw [bv,map_smul,map_smul] at mixed
  calc
    B (C v) = l⁻¹ • (l • B (C v)) := by rw [smul_smul,inv_mul_cancel hl,one_smul]
    _ = _ := by rw [mixed,smul_smul]; congr 1; field_simp; ring

-- Nonoverlapping neighboring factors may be chosen by either parity of the
-- defective midpoint. The larger of the two classes contains at least half.
theorem disjointBudget (even odd : Nat) : even+odd ≤ 2*max even odd := by omega
end FK27Windows



