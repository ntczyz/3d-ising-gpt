# Round 131 · Which step connects the packed integer table to a cubic Ising box?

Fix all exterior spins to plus, divide every bond weight by its aligned value, and write w=exp(−2K). An interior of size a×b×c has a slices of n=bc spins. If s is one slice, row(s) counts disagreeing transverse bonds and the transverse exterior bonds, while cap(s) counts occupied spins facing one end. Consecutive slices have one physical bond for each mismatch. A dimension equal to one has two distinct exterior faces. The recurrence for an end fixed to s is

    F₁(s) = w^(row(s)+cap(s))
    Fⱼ₊₁(s) = w^row(s) Σₜ w^Ham(s,t) Fⱼ(t)
    Zₐ = Σₛ w^cap(s) Fₐ(s).

On one bit, the vertical kernel is [[1,w],[w,1]]. Its recursive tensor product computes the exact above Hamming kernel by alternating additions over paired coordinates. `Butterfly131.butterfly`, `slice_transfer`, and `partition_direct` prove this for every slice size, every positive length and any commutative semiring. `ButterflyGeometry131.encode`, `coordinates` and `hamming_spins` also identify the Boolean slice numbering, one-to-one spin coordinates, and each vertical bond counted by the Hamming distance.

`ButterflyDigits131.energies` lists one exponent for each layer-by-layer spin assignment. It is a proof definition and need not be materialized on a large box. `physical_sum` equates the corresponding spin sum at arbitrary symbolic w with the fast contraction. `length_energies` gives exactly 2^(abc) assignments. Set B=2^(abc+1). The integer represented by the tree contraction at B has the count of energy-k configurations in its kth digit. The proof in `digit_counts` peels off zero-energy states and shifts all other exponents one unit, reusing the strict bound on the number of states. This does not assume anything about carry formation in intermediate arrays.

`ButterflyTable131.all_boxes_48` independently evaluates the unmasked polynomial contraction with the tree algorithm and checks all energy-array entries in the boxes used by `BrickLT130.coefficients 48`. `ButterflyTable131.all_valid` further checks the coefficient convolution with the explicitly reconstructed histogram. The latter statement has quantifiers over every positive sorted triple c≤b≤a with 8≤a+b+c≤13. These two computations are in `ButterflyRaw131.lean`, and reuse the original packed table only as the value being checked. `ButterflyTable131.physical_rec` converts the finite certificate into the exact integer convolution using the energy-k configuration counts from `energies`, for every such triple and k≤48. The native finite certificates use Lean's native computation trust base. The symbolic transfer and digit proofs use kernel-checked tactics.

`ButterflySeam131.perimeter_transfer` is a separate geometric statement directly about the boundary of finite subsets of the unbounded cubic lattice. Set A in x≤m, let T be its last slice, and attach any finite slice S in x=m+1. If side(S) counts y- and z-directed boundary bonds of the isolated slice, the following holds exactly.

    per(A∪S)+|T| = per(A)+side(S)+|S|+|T△S|.

The proof identifies all shared bonds individually with T∩S and partitions a single isolated slice's boundary into side(S) and its two caps. It holds without size restrictions. `ButterflyGeometry131.cube_histogram` and `brick_histograms` independently prove equality with the finite-subset perimeter histogram for the 2×2×2 cube and every positive a+b+c≤5 through k=48.

The cross-section update and digit computations establish a substantial interface to the project’s real-lattice series. For arbitrary boxes the remaining identification is between the executable transverse row cost and the y,z-directed boundary of the corresponding subset of the plane, followed by re-indexing the multi-slice sum as the powerset of the cuboid used by `BrickTable131.hist`. The geometric identity above makes this final comparison purely transverse at each insertion.
