import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.List

namespace TiltedLocal

-- The site ordering is (0,0),(0,1),(0,2),(1,0),(1,1),(2,0).
def z : Array Nat := #[4344673,2606501,1618592,1446242,1837086,1579200,1012266,1528642,2606501,1594336,1446242,1583715,1130218,1000000,1089270,1742731,1837086,1130218,1012266,1089270,1140986,1022333,1079829,1743197,1579200,1000000,1528642,1742731,1022333,1095711,1743197,2874401,2874401,1743197,1095711,1022333,1742731,1528642,1000000,1579200,1743197,1079829,1022333,1140986,1089270,1012266,1130218,1837086,1742731,1089270,1000000,1130218,1583715,1446242,1594336,2606501,1528642,1012266,1579200,1837086,1446242,1618592,2606501,4344673]

def bit (s i : Nat) := s / 2^i % 2
def star (s i j k : Nat) := bit s i + bit s j + bit s k
def stars (s : Nat) := [star s 9 6 8, star s 8 5 7, star s 7 2 3,
  star s 6 4 5, star s 5 1 2, star s 4 0 1]
def weights (u v n : Nat) : Nat × Nat :=
  (u^(3-n)*v^n, u^n*v^(3-n))
def total (w : Nat × Nat) := w.1+w.2

-- Expand the expectation over the six independent output bits.
def tensor : List (Nat × Nat) → Nat → Nat
  | [], a => z[a]!
  | w::ws, a => w.1*tensor ws (2*a) + w.2*tensor ws (2*a+1)

def good (u v num den s : Nat) : Bool := Id.run do
  let ws := (stars s).map (weights u v)
  let norm := ws.map total
  let localRow := (norm[0]! * norm[1]! * norm[3]!)^2
  return decide (den * localRow * tensor ws 0 ≤
    num * (u*v)^9 * z[s/16]! * norm.prod)

set_option maxRecDepth 25000
set_option maxHeartbeats 0

def batch (u v num den k : Nat) : Bool :=
  (List.range 16).all (fun i => good u v num den (16*k+i))

theorem z_positive : z.toList.all (fun a => decide (0<a)) = true := by decide

theorem certificate_14 (k : Fin 64) : batch 14 9 122304 1000 k = true := by
  fin_cases k <;> decide

theorem certificate_779 (k : Fin 64) : batch 779 500 123554 1000 k = true := by
  fin_cases k <;> decide

#print axioms certificate_14
#print axioms certificate_779

/-
Finite cluster method. Write D={(x,y) : x,y≥0, x+y≤2}, n=6, and
I={(0,0),(1,0),(0,1)}, m=3. For periodic width ≥4 the translated
patches each contain six distinct sites and each site is covered exactly
six times. Given input spins s, the output spins t are independent with
weights exp[±K(s_i+s_{i+x}+s_{i+y})]. Let r_i be their two-weight sum,
and let P_s be this product probability. The transfer operator is
C(s,t)=(prod_i r_i(s)) P_s(t). Use the trial vector
V(s)=prod_j z(s_{j+D})^(1/n). Coordinatewise Hölder gives
E_s V(t) ≤ prod_j (E_s z(t_{j+D}))^(1/n). Indeed, integrate one
output bit at a time; only n patch factors depend on it. Apply ordinary
n-factor Hölder with all exponents n to them, moving this bit's
expectation inside their n-th roots; the other factors pass through.
Induction integrates every bit. Because each interior star occurs
exactly m times upon translation, group the exact row normalization:
G_s=(prod_{i in I} r_i(s))^(n/m). Thus
 (C V)(s)/V(s) ≤ prod_j [G_{s,j} E_s z(t_{j+D}) / z(s_{j+D})]^(1/n).
If the bracket is bounded by U for all input patches, Collatz gives
rho(C) ≤ U^(N/n), N = number of spins per plane. Taking the standard
bulk limit yields p3 ≤ (log U)/n.

Both certificates explicitly check this local condition. The ten bits
are the six sites of D in the order above followed by the outer fringe
(0,3),(1,2),(2,1),(3,0), most significant bit first. For q=e^(2K)=u/v
the two output weights with a aligned input bits are weights(u,v,a)
divided by (uv)^(3/2). Thus G=(norm[0]*norm[1]*norm[3])^2/(uv)^9;
tensor computes the integer numerator of E_s z exactly. z was discovered
by repeatedly updating each entry to the maximum, over the four fringe
bits, of G times its conditional expectation and then rescaling; the
proof only uses positivity and the final array. At the two endpoints
K=.5 log(14/9), .5 log(779/500), the pressure upper bounds are
(log 122.304)/6 and (log 123.554)/6. Interpolate using convexity of
the pressure in K for upper bounds throughout this interval.

Convergence of the family. Use square patches D=[0,L-1]^2 with L≥2,
n=L², I=[0,L-2]^2 and m=(L-1)². For any assignment on the input fringe,
compare the local kernel H_s(t)=G_s P_s(t_D) with C_D, the free-square
transfer matrix formed by dropping all external bonds. Exactly 2L bonds
are dropped. In H_s(t) the additional ratio of row normalizations is
(prod_I r_i)^((n-m)/m) / prod_{D minus I} r_i. This is bounded by
(cosh(3K)/cosh(K))^(n-m) for ferromagnetic K. Thus for all fringes
H_s(t) ≤ exp(2KL) (cosh(3K)/cosh(K))^(2L-1) C_D(s_D,t).
Choosing z to be a positive Perron vector of C_D shows the optimal
cluster pressure upper bound exceeds p3 by at most
2K/L+(2L-1)/L² * log(cosh(3K)/cosh(K)). Here log(rho(C_D))/n ≤ p3
follows by tiling a plane by disjoint free squares and restoring the
deleted ferromagnetic bonds. Lattice assembly, this convergence estimate,
and the thermodynamic limit are mathematical arguments in this comment;
the Lean statements check the independent finite integer certificates.
-/
end TiltedLocal
