# Round 62. Decorating the exact height sector and testing the physical root

Keep all conventions of Resume61. Results below are low-q Taylor statements
for fixed finite sections, and the exact excursion identities retain q and z.

## One or many backward steps, without truncating their duration

Index transitions by 0,...,k and examine the k intermediate slices after
transitions t=0,...,k-1. At every site take h to be the LAST forward flip.
Its baseline bit (minus=1) is [t>=h]. Before h add a unique ordered list of
intervals [a,b) in which the actual bit is 1, with a<b<next a (or h).
Each interval contributes one backward flip. This parametrizes all crossing
histories provided the first transition doing any flip is 0, the last is k,
and no internal slice is empty or full. Internal idle steps are allowed.

For exactly one interval at v choose transitions a<b<c=h_v. Other sites
have ordinary heights h_j. The no-interior-vacuum condition is equivalent
to min(other h)<=b<=max(other h) in addition to anchoring the first and
last transitions. During [a,b) a late ordinary column prevents an early
full slice; during [b,c) an early ordinary column prevents an empty slice.
On an incident edge to a neighbor of height h the correction to |c-h| is

    (b-a) - 2 max(0, b-max(a,h)).

Thus summing over v, all heights, and all such a,b (with min of first times
zero) with weight q^(N+2+sum of base edge differences+sum of these corrections)
times z^(-k), k=max of last heights, sums the entire one-backflip sector.

For any number of intervals let X_i be their union at site i. Relative to
the ordinary height surface, the correction on an edge ij is

    sum_{t in X_i}(1-2[t>=h_j]) + sum_{t in X_j}(1-2[t>=h_i])
       -2 |X_i intersect X_j|.

The full exponent includes N plus twice the number of intervals and the
base edge differences. This follows by expanding binary mismatch u+v-2uv
at each time, since each insertion is disjoint from its own baseline.
This gives an exact interface representation with only pairwise neighboring
interval overlaps and the above global excursion constraint. The interval
lists have unbounded length. Keeping the same valid histories and dropping
only the negative overlap term defines an unambiguous independent-insertion
approximation. For q<1 it underweights every decorated crossing with contact.

## First feedback in the physical eigen-equation

Write B/q^N for the Schur cross-entry and A for the diagonal entry. Use
n_j, C from round 61. Let D6 be the number of single intermediate subsets
with 2|S|+e(S)=6. At fixed z the diagonal coefficients at q^4, q^5, q^6
are respectively C/z, D5/z, D6/z+C/z² with D5 defined analogously.
Two intermediate slices of diagonal cost six must be the same singleton
with cut two. The derivative at z=1 has sixth coefficient -D6-2C.
Write M6 for n6 plus all nested pairs (allow equality) with cuts summing
to 6, plus all nested triples of cut-2 sets. Let H count ordered pairs of
cut-2 sets with |S minus U|=1. Then at z=1 the relative q^6 crossing
coefficient is M6+H. Substitution of z=lambda± into the order-two
crossing term n2 q²/z yields -C n2 at relative order six after averaging
(the leading ±q^N cancels, N>=5). The divided difference of A contributes
-D6-2C and multiplication of its fourth coefficient by n2 gives another
-C n2. Higher derivative terms from shifting z in the slope begin only
at order eight. Therefore

    [q^6] (lambda+ - lambda-)/(2q^N) = M6 + H - (D6+2C+2C n2).

For 2x3 the three terms are 252+52-106=198; for 2x4, 596+60-122=534;
for 3x3, 592+28-73=547; for 3x4, 936+28-74=890. To isolate the effect
on lambda+ alone keep the exact A and replace B by its monotone sector.
The difference of the implicit roots has leading term H q^(N+6):
the slope of the right hand side vanishes at q=0 and z tends to 1.
Thus all 52 survive in this precise comparison. The total physical
splitting coefficient 198 includes diagonal and monotone effects.

## First contact between adjacent decorated columns

Relative exponent >=8 for any overlap: at least two backward steps and
two hidden cuts, each >=2. At order eight one must have two intermediate
slices S,U of cut two and S minus U exactly the endpoints of an edge.
Both decorations cover the first intermediate time only. There are 16
such ordered pairs for 2x3, 22 for 2x4. Dropping the overlap raises their
exponent by two, so this count is exactly the first missing coefficient
of B/q^N at z=1 (or count/z² before substitution).

For EVERY open HxW rectangle with H,W>=3, order eight is absent. To see
this, with cut two the numbers of horizontal and vertical cuts must both
be one: zero in either direction would replicate every cut in the other
direction at least three times. There is just one nonconstant row and one
nonconstant column. All remaining rows and columns agree at their
intersections, so the minority bit is a singleton at their crossing.
Its degree is two, hence it is a corner. For two such singleton or
complement sets the size of S minus U is 0,1,N-2 or N-1, never 2.
At relative order nine a contact IS possible: S is a corner and its
adjacent noncorner boundary neighbor (cut three), U another corner
outside S (cut two). Therefore ignoring the pair overlap first changes
the physical even root at order q^(N+9) for every such rectangle if A is
kept exact. No cancellation at this first order: every omitted overlap
raises cost in the comparison ensemble. At this order exactly two hidden
cuts occur, with costs 2,3 in either order and exactly two reversed sites
forming an edge. Their counts are 64 and 56 on 3x3 and 3x4. This does
not yet supply a closed recursion for arbitrarily many intervals.

Wall62.lean proves the local edge insertion and two-decoration identities,
the clipped interval identity, the 2x3 combinatorial counts and the
order-12 independent two-branch difference using the physical matrix.
Wall61's jet procedure was parameterized by order; its prior theorem
was recompiled. Wall62.py independently solves the physical jets and
checks the diagrams for all four sections; the general root series and
rectangle classification are written mathematics. Next target: integrate
arbitrary intervals on a single column at fixed neighboring histories
in the presence of the global vacuum constraint, or sum connected
contact families before taking the large-section limit. Original problem
remains open; no claim about convergence near criticality.
