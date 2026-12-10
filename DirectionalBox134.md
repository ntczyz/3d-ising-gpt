# Direction-tagged independent bulk coefficients

Let t_i be the squared activity tanh(K_i)^2. The observable f is the
thermodynamic logarithm per vertex of the finite-box even-subgraph polynomial.
Using only finite open-box edges, the computed coefficients of f are

| powers of (t1,t2,t3) | coefficient |
|---|---:|
| (3,3,3) | 55027936/3 |
| (3,3,4) and permutations | 192376810 |
| (4,4,4) | 55356742007 |

For `DirectionalBox134.py`, each horizontal edge independently toggles its
two endpoint bits, adding one to its own activity exponent. In a longitudinal
step the occupied even set is charged half its cardinality in t3. Local
endpoints start and end at the empty state. Take formal logs before the
three backward box differences. At directional grade (i,j,k), connected
log supports have side spans at most (i,j,k) because every occupied coordinate
cut must be crossed at least twice. One difference along each direction
removes the translation-placement factor for all sufficiently large boxes.

For grade (4,4,4), `DirectionalBox134_span.py` uses support classes to avoid
the 2^24 even port vectors of a full 5x5 transverse section. A=L4-L3 and
B=L5-2L4+L3 along an axis denote backward box difference operators counting,
respectively, supports of span <=3 and exactly 4. By permutations of axes,
the answer is AAA+3AAB+3ABB+BBB. Compute AAA directly. For each remaining
term place one B along z. At total z grade four, each of its four internal
cuts must have exactly two selected bonds. Keep one nilpotent marker per cut;
the desired log coefficient is the cumulant occupying all markers.

Every planar odd-source kernel W(S) is calculated by visiting the affine
copy of the planar cycle space with boundary S. The basis is formed by all
elementary plaquettes, with no linear dependencies on an open rectangle.
Reflection classes of the two-site sources can be aggregated since the
horizontal and vertical variables are separately preserved. Set w=W(empty)
and let K(P,Q)=W(P xor Q) for two-site P,Q. For a contiguous l-cut run the
weight divided by the free-plane factors is
h_l = [sum_{P,Q} W(P) (K^(l-1))(P,Q) W(Q)] / w^(l+1).
Weights for disconnected runs multiply. Extracting all four distinct markers
in the logarithm yields h4 - 2 h1 h3 - h2^2 + 3 h1^2 h2 - h1^4.

Computed AAA=-12391041185. The z-span-4 contributions before x,y differences
are listed below. Values can have either sign after the logarithm.

| planar shape | t1^4 t2^4 coefficient |
|---|---:|
| 3x3 | -237638604 |
| 3x4 | -128255990 |
| 3x5 | 2886122168 |
| 4x4 | 7049777840 |
| 4x5 | 29925650406 |
| 5x5 | 93619160540 |

Direct all-port propagation of the actual 3x3, 3x4 and 4x4 layers with z
lengths 3,4,5 gave exactly the same three second differences as the pair
algorithm. The programs check integer range bounds for their dense unsigned
arithmetic. The sparse truncated convolution, rational division for logarithms
and final cumulant are handled by arbitrary-precision integers/Fraction.
These are exact computations, not a formal verification of the programs.
