import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace SeamTube26
open scoped BigOperators

-- The new column has its own free-chain partition function; only its links
-- to the old columns are interpolated. Their log gains are monotone by GKS.
theorem insertion {ι : Type*} (edges : Finset ι) (small large : ι → ℝ)
    (chain old near full : ℝ) (new : near=old+chain+∑ e ∈ edges, small e)
    (big : chain+∑ e ∈ edges, large e ≤ full)
    (hle : ∀ e∈edges, small e≤large e) : near-old ≤ full := by
  have h := Finset.sum_le_sum hle
  linarith

-- A Collatz test against a positive left eigenvector of a nonnegative matrix,
-- after multiplying row inequalities by that vector and summing.
theorem perron_interval (lo hi rho mass : ℝ) (hm : 0<mass)
    (a : lo*mass≤rho*mass) (b : rho*mass≤hi*mass) : lo≤rho ∧ rho≤hi := by
  exact ⟨(mul_le_mul_right hm).1 a,(mul_le_mul_right hm).1 b⟩

theorem difference (p plus minus lower upper : ℝ) (h : plus-minus≤p)
    (a : lower≤plus) (b : minus≤upper) : lower-upper≤p := by linarith

theorem seam (p f g : ℝ) (h : f+2*(g-2*f)≤9*p) : (2*g-3*f)/9≤p := by
  linarith

-- An explicit footprint in the past of y-major, x-minor lexicographic order.
def footprints : List (List (Int × Int)) :=
  [[(-3,-1),(-3,2),(-3,2),(-2,2)],
   [(-3,-1),(-4,2),(-3,2),(-2,2)],
   [(-4,-1),(-4,2),(-3,2),(-2,1)],
   [(-4,-1),(-4,2),(-3,2),(-2,1),(0,0)],
   [(-4,-1),(-4,2),(-3,1),(-2,1),(-1,0)]]
def fits (rows : List (Int × Int)) : Bool :=
  (rows.enum).all fun entry =>
    let y := -(entry.1 : Int)
    let hi := entry.2.2
    (entry.2.1 ≤ hi) && (y<0 || (y==0 && hi<0))
theorem inside : footprints.all fits := by native_decide
end SeamTube26

