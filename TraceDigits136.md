# Modulo four and eight for the two-particle-block trace series

\(V_2(s)=\sum_{j\ge0} M_{2j}s^j\) uses the same rational moment as
TraceThree136. Casting its integer \(3\times3\) Toeplitz determinant into
\(\mathbb Q\) recovers that moment exactly; positivity gives the corresponding
natural number without altering it. Clearing the known moment formula, then
applying mathlib's Kummer theorem to the central binomial coefficient, gives
\[
\nu_2(M_{2j})+3=s_2(j+1)+2s_2(j+2),
\]
where \(s_2\) is the sum of the binary digits. The carry identity used twice
here is \(s_2(n+1)+\nu_2(n+1)=s_2(n)+1\).

For \(j=2a+1\) the valuation is \(3s_2(a+1)-1\); modulo eight, precisely
the indices \(j=2^k-1,\ k\ge1\), contribute four. For \(j=2a\) the
valuation is \(s_2(a)+2s_2(a+1)-2\). If \(a>0\) and \(a+1\) is not a power
of two, the valuation is at least three. If \(a+1=2^k\), the valuation is
exactly \(k\). The residues at \(j=0,2,6\) are \(1,2,4\), respectively.
Therefore
\[
V_2(s)\equiv 1+2s^2 \pmod4,\qquad
V_2(s)\equiv 1+2s^2+4s^6+4\sum_{k\ge1}s^{2^k-1}\pmod8.
\]
These are Lean theorems in the formal power series rings over ZMod 4 and
ZMod 8, including an all-indices characterization of the last support.

The nonzero coefficients on the tail are four, separated by unbounded
gaps. Lean proves the sequence modulo eight is not eventually periodic.
It also proves directly that for every pair of polynomials \(P,Q\) over
\(\mathbb Z/8\) with \(Q(0)\) a unit, \(Q(s)V_2(s)\ne P(s)\). Indeed,
choose a nonzero coefficient preceded by more than \(\deg Q\) zeroes and
past \(\deg P\). Multiplication leaves \(4Q(0)\ne0\) at that index. This
obstruction is for the trace sector at a cyclotomic resonance; its
characteristic-zero generating series already satisfies a linear
differential equation.

TraceDigits136.lean uses the existing TraceThree136 module and mathlib
4.8.0. The proof imports the cached Mathlib.NumberTheory.Padics.PadicVal;
the prebuilt E-drive Mathlib.Data.Nat.Choose.Central is also on the Lean
module path. A first compilation missed that C-to-E module-path overlay,
then succeeded after adding it. The final scope includes the integral
lift, binary identity, both formal series reductions and the polynomial
quotient exclusion.
