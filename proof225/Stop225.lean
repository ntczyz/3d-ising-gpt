import Sample225
import Tail225
import Cube224
set_option autoImplicit false
namespace Certificate225
open Pinned215 Boundary214
theorem getCert (M m E U cap ε : ℝ) (h : 2*(M^2-m^2)^3≤243*(U-E)) (b : U-E≤cap)
    (p : 0≤m) (l : m≤M) (e : 0≤ε) (a : 243*cap≤2*ε^6) : M-m≤ε := by
  have t := Release224.momentPower m M _ p l h
  by_contra v
  have d := pow_lt_pow_left (lt_of_not_ge v) e (show (6:ℕ)≠0 by decide)
  linarith only [t,b,a,d]

theorem canStop (X Y : Pair) (n : ℕ) (r θ E m ε : ℝ)
    (p : 0<r) (q : r<1) (x : energy Y r-cost r θ≤E)
    (h : 2*((X.M r)^2-m^2)^3≤243*(energy X r-E))
    (a : 0≤m) (b : m≤X.M r) (e : 0≤ε)
    (g : 243*certificate X.u X.v Y.u Y.v n r θ ≤ 2*ε^6) :
    X.M r-m≤ε :=
  getCert _ _ _ _ _ _ h (zeroRemoved X Y n r θ E p q x) a b e g

theorem localStop (X Y : Pair) (n : ℕ) (r θ E m ε : ℝ)
    (p : 0<r) (q : r<1) (x : energy Y r-cost r θ≤E)
    (h : 2*((X.M r)^2-m^2)^3≤243*(energy X r-E))
    (a : 0≤m) (b : m≤X.M r) (e : 0≤ε)
    (g : 243*certificate X.u X.v Y.u Y.v n r θ ≤ 2*ε^6)
    (w : ℕ→ℝ) (S : ℝ→ℝ) (s : ℝ) (z : realises w S)
    (i : 0≤S r-s ∧ S r-s≤X.M r-m) (d : S r≤1) :
    |corrected (r^n) (window w n r)-s| ≤ radius (r^n)+ε :=
  bound_pin _ _ _ _ _ _ _ (canStop X Y n r θ E m ε p q x h a b e g) i
    (centered _ _ _ (pow_nonneg p.le _) d (sharp w S z r p q n))

#print axioms getCert
#print axioms canStop
#print axioms localStop
end Certificate225
