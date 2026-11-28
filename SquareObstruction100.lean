import Split100

namespace SquareObstruction100
open Filter Topology

-- A local statement suffices. The factorization need only agree near a.
theorem exclude_square (F c g : ℂ → ℂ) (a f' c' g' : ℂ)
    (fder : HasDerivAt F f' a) (simple : f' ≠ 0) (zero : F a = 0)
    (cder : HasDerivAt c c' a) (unit : c a ≠ 0) (gder : HasDerivAt g g' a) :
    ¬ (F =ᶠ[𝓝 a] fun z => c z * (g z * g z)) := by
  intro factor
  have point := factor.self_of_nhds
  change F a = c a * (g a * g a) at point
  have prodzero : g a*g a=0 := (mul_eq_zero.mp (point.symm.trans zero)).resolve_left unit
  have gz : g a=0 := (mul_eq_zero.mp prodzero).elim id id
  have same := (cder.mul (gder.mul gder)).congr_of_eventuallyEq factor
  have eq := fder.unique same
  exact simple (by simpa [gz] using eq)

-- Move the second source one transverse step. At a zero of B₀=I₀(2s)
-- the two Bessel recurrences give r F'' = -3 F' for F=B₀ B₁.
theorem off_axis_shift (r p q : ℂ) (bessel : r*q = -3*p) :
    r*p+r^2*(q/2) = -(r/2)*p := by
  linear_combination (r/2)*bessel
end SquareObstruction100
