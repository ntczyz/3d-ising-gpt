import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Cast.Basic

namespace ShortLayers101

-- Two short separations reconstruct the first extra pair of vertical bonds.
-- n=d-2 avoids division even at Fourier modes where g vanishes.
theorem first_feedback {R : Type*} [CommRing R] (g j w : R) (n : Nat) :
    (n+1:R)*g^n*(2*j*g^2+2*w*g) -
      (n:R)*g^(n+1)*(2*j*g+w) =
      2*j*g^(n+2)+(n+2:R)*w*g^(n+1) := by ring

-- Rank-one propagation plus a tail that has at least one additional
-- factor z per step. This determinant cancels the entire single-mode term.
theorem hankel_tail {R : Type*} [CommRing R] (amp rate z a b c : R) (n : Nat) :
    (amp*rate^n+z^n*a)*(amp*rate^(n+2)+z^(n+2)*c)-
      (amp*rate^(n+1)+z^(n+1)*b)^2 =
      z^n*(amp*rate^n*z^2*c+amp*rate^(n+2)*a-
      2*amp*rate^(n+1)*z*b+z^(n+2)*(a*c-b^2)) := by ring
end ShortLayers101
