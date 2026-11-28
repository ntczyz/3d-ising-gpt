import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace ColumnBonds22
-- x=exp(K A), y=exp(K B), z=exp(K C).
noncomputable def ch (v : ℝ) := (v+1/v)/2
theorem ladderMinor (x y z : ℝ) (hx : x≠0) (hy : y≠0) (hz : z≠0) :
  ch (x*y*z)*ch (x/y*z)-ch (x*y/z)*ch (x/y/z) =
    (x^2-1/x^2)*(z^2-1/z^2)/4 := by
  unfold ch
  field_simp
  ring
theorem factorPos (x : ℝ) (h : 1<x) : 0 < x^2-1/x^2 := by
  have h2 : 1<x^2 := by nlinarith [sq_nonneg (x-1)]
  have hp : 0<x^2 := by linarith
  have inv : 1/x^2<1 := (div_lt_iff hp).2 (by linarith)
  linarith
-- An Ising column is uniquely reconstructed from its base and vertical bonds.
def bonds (s : Bool) : List Bool → List Bool
  | [] => []
  | x::xs => (s != x)::bonds x xs
def spins (s : Bool) : List Bool → List Bool
  | [] => []
  | b::bs => (s != b)::spins (s != b) bs
theorem fromSpins (s : Bool) (xs : List Bool) : spins s (bonds s xs)=xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases s <;> cases x <;> simp [spins,bonds,ih]
theorem fromBonds (s : Bool) (bs : List Bool) : bonds s (spins s bs)=bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => cases s <;> cases b <;> simp [spins,bonds,ih]
end ColumnBonds22

