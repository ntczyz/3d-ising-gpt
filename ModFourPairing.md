# From the finite-graph mod-two Pfaffian to a mod-four correction

The target is the zero-field high-temperature polynomial on a finite, loopless simple graph,
`D = sum_even F product_{e in F} x_e`. Independent edge variables can afterwards all be
specialized to `t = tanh K`. The following is a finite-graph derivation, independent of
the arithmetic identification of the thermodynamic series in arXiv:2612.02396v1.

## Signed coefficient

Choose vertex and edge orders. List the two half-edges of each edge consecutively, at its
smaller endpoint first. Form a skew-symmetric matrix on the resulting list. Above the
diagonal give the external pair of each edge entry 1; for two half-edges at the same
vertex give the entry the product of their half-edge weights; set all remaining entries
to zero. Give the first half of each edge weight x_e and the second weight 1. Write P
for the Pfaffian over the integer polynomial ring.

Every matching selects a set F of edges whose two half-edges are both internally paired.
F is even. The external pairs are adjacent, and their removal preserves the sign. Sort
the remaining half-edges stably by vertex. This has sign (-1)^I(F), with I the inversion
count in the remaining endpoint word. In sorted order the internal pairing sum factors
over vertices. At a vertex factor out all its incident half-edge weights. The remaining
Pfaffian of the skew matrix with upper entries one is 1 in every even size: expansion
at the first row gives the alternating sum of an odd number of ones, by induction on
size. Thus the coefficient of x_F in P is exactly (-1)^I(F).

For edges e<f put c_ef = number of endpoint pairs a in e, b in f with a>b, reduced
modulo two. No inversions occur within an edge. The parity of I(F) is exactly the sum
of c_ef over the pairs in F.

## Correction operator

Let Pi_e retain the monomials containing x_e (on multilinear inputs it equals x_e times
partial differentiation in x_e). For a pair with c_ef=1 the commuting integer operator
1-2 Pi_e Pi_f reverses the sign of exactly the monomials containing that pair. Therefore

    D = [ product_{c_ef=1} (1 - 2 Pi_e Pi_f) ] P .

Modulo four this becomes

    D = P + 2 sum_{c_ef=1} Pi_e Pi_f P    (mod 4).

The projected Pfaffian is P minus its two single-edge zero specializations plus its
double-edge zero specialization. These are ordinary Pfaffians evaluated with the
declared weights. Edge projection must precede uniform temperature specialization.
Modulo 2^k it suffices to expand the product through k-1 chosen pairs. For fixed k this
uses at most O(m^(2(k-1))) pair tuples for m edges. At unrestricted precision the
expression still grows with the graph and k. Signs and the integer polynomial P depend
on the chosen ordering. The recovered polynomial D does not.

## Checks and limits of verification

For one square in the orders used in the script, P=1-t^4 and D=1+t^4. For the open
elementary cube the true coefficients at orders (0,4,6,8) are (1,6,16,9); P gives
(1,-6,-8,-3). In this particular uniform cube the coefficient corrections all happen to
vanish modulo four. The single-square example shows that this simplification is not universal.

`ModFourPairing.py` forms the actual ordered skew matrix and expands its Pfaffian by
row recursion. It checks both the direct even-subgraph expansion and the edge-deletion
mod-four formula at two integer weight settings on each of three small lattices.
`ModFourPairing.lean` checks the alternating sum used locally and the mod-four
correction of a signed term, including its extension to any list of terms. Compiled
using Lean 4.8.0 and mathlib 4.8.0. A fourth theorem checks the signed
monomials (positive constant, negative fourth power) by executing a Pfaffian row
expansion on the square, with no axiom dependencies. The first three audit lines list only propext, Quot.sound
and (for alternating_odd) Classical.choice. The identification of the finite-graph
Pfaffian coefficient with the inversion sign is the combinatorial proof above, and is not
formalized in Lean in this file. Neither is a thermodynamic arithmetic formula claimed.
