import BrickSum131
import ShapeLimit131
import SmallBox131

namespace BrickAlgorithm131
open scoped BigOperators

/-- The integer sum over all ordered box dimensions and the six width corrections. -/
def numerator (p H k : Nat) : ℤ :=
  ∑ d∈Finset.antidiagonal H,BrickSum131.signedWeight d.1*
    ∑ c∈Finset.antidiagonal d.2,∑ b∈Finset.antidiagonal c.1,
      SmallBox131.energyBox p b.1 b.2 c.2 k

theorem physical (k p H : Nat) (hk : k≤p) (large : (k+6)/4≤H) :
    numerator p H k=3*CubicBranch130.coeff k := by
  have idn := (BrickSum131.finite_boxes k H large).trans (ShapeLimit131.bulk k)
  simp only [BrickSum131.combine,SmallBox131.coeff_brick p _ _ _ k hk] at idn
  unfold numerator
  exact_mod_cast idn

def coefficient (k : Nat) := numerator k ((k+6)/4) k / 3

theorem coefficient_correct (k : Nat) : coefficient k = CubicBranch130.coeff k := by
  rw [coefficient,physical k k ((k+6)/4) (le_refl _) (le_refl _)]
  omega

theorem correlation (K : ℝ) (cold : Real.exp (-2*K)<JetDisk130.radius) :
    FreeState105.correlation K 1=1-∑' k : Nat,(coefficient k:ℝ)*Real.exp (-2*K)^k := by
  simpa only [coefficient_correct] using CubicBranch130.cubic_ising K cold

end BrickAlgorithm131
