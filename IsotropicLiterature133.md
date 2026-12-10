# Isotropic bulk high-temperature normalization and an independent checksum

For nearest-neighbor spins on the simple cubic lattice, with no field and
uniform coupling, set (z=\tanh K), (Z_{\rm site}=2\cosh^3(K)\exp(F(z))).
Here (F=\lim |V|^{-1}\log D) is the logarithm of the even-subgraph polynomial
per vertex. Compare Table I of [Arisue–Fujiwara](https://arxiv.org/pdf/hep-lat/0209002#page=3)
to Table 2 and equations (16–17) of [Guttmann–Enting](https://arxiv.org/pdf/hep-lat/9212032#page=21).
AF tabulates coefficients of the reduced logarithm, GE those of its
exponential. The one-edge factor follows directly from
`exp(K*s*t) = cosh(K)*(1 + z*s*t)` and three bonds per bulk vertex.

`IsotropicLiterature133.py` transcribes the overlapping series through order
22 and checks the exact derivative identity `(exp F)' = F' exp F`.
It also implements an unrelated-to-the-tables computation from the edge subsets.
On each free box it evaluates D with successive edge toggles in an even-endpoint
basis and exact truncated integer coefficients. In the logarithm, disconnected
supports disappear when all other edge weights are set to zero. A connected
support of spans s_x,s_y,s_z has product_i max(0,n_i-s_i) translates in
a box of side lengths n_i. Two backward differences in each coordinate leave
precisely the support classes whose spans are n_i-1. Each contributing
monomial is made of complete even configurations, hence traverses every
occupied coordinate cut at least twice, counting multiplicity. A term of
degree k has sum of spans at most floor(k/2). This gives a complete finite
sum for each bulk coefficient without fitted extrapolation.

The direct open-box computation was run through order 20 and matched every
coefficient, including all vanishing odd orders. For order 20 run
`python -c "from IsotropicLiterature133 import compare_tables; compare_tables(20)"`
from this directory. The default order 16 takes a smaller box set and also
performs the same two-publication comparison through 22. This is exact
integer/rational computational evidence; the physical finite-box extraction
and its connection to the published coefficients have not been formalized
in Lean here.
