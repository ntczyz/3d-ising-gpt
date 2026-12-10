# Growth of the full highest-pole sector

For the equal-transverse-activity expansion in Li et al., use the
coefficientwise identification of all highest-pole coefficients by
[Tu, Proposition D.2](https://arxiv.org/html/2611.37518v1#A4).
At the principal primitive rth root the source vector on translated
configurations of n=2r particles in the infinite square lattice has finite
support, is nonzero, and can be made nonnegative by one common phase.
The hopping operator A allows a particle to move one lattice step into
an empty site. Give horizontal moves weight a>0 and vertical moves b>0.
The source may be evaluated at the same two positive activities, held fixed
in the following walk argument. Translation classes retain multiplicities
of hops. Write H_j=〈v,A^(2j)v〉 for the leading coefficient up to its fixed
common scalar. Then

    lim H_j^(1/j) = [2n(a+b)]².

For the upper bound each particle has at most two horizontal and two
vertical moves. The absolute row and column sums are bounded by 2n(a+b).
This bounds the operator norm by the same number.

For the lower bound, assign one particle per square in n widely separated
disjoint L×L squares. The seed can reach some configuration w of this
type in a finite number m of moves with positive total path weight.
For instance, the n-subset graph of a finite connected tree containing
both configurations is connected. To prove this, fix a leaf as required
by the target: slide the nearest particle there if it should be occupied,
or move the nearest vacancy to it if it should be empty. The intervening
vertices are respectively vacant or occupied. Remove the fixed leaf and
induct. If no move is needed at a leaf just remove it.

Constrain the middle walk to these n boxes. Their product-graph adjacency
B has a positive eigenfunction given by the product of the one-dimensional
Dirichlet sine waves in both coordinates of each square. Its eigenvalue is
λ_L=2n(a+b)cos(π/(L+1)). By symmetry and Cauchy–Schwarz the w-to-w weight
of 2j steps, ‖B^j e_w‖², is at least λ_L^(2j) ψ(w)²/‖ψ‖². The outbound
and return paths just cost a fixed strictly positive prefactor. Keeping
the actual lattice hop as part of each step ensures that passing to
translation classes does not undercount those paths. Now take j→∞ at fixed
L, then L→∞. This proves the limit for every positive pair of weights.
The argument is about the highest cyclotomic pole; no claim is made about
the exponential growth of all Ising coefficients at a fixed real K.

An immediate quantitative comparison applies when r=2 or 3, for which
the two-plane response reaches the same highest pole order as the full
transverse coefficient. With a=b=1, the bulk walk has rate (8r)² while
the two-plane trace integral has rate (4r)². At transverse grade
2r−1+j, the jth root of the absolute ratio of the two rows with minimum
transverse index one to the full highest coefficient thus tends to 1/4.
At r=2 the numerator sequence is exactly the boxed-plane-partition sequence
in TraceChamber136.md. At larger r≥4 the two-plane sector already has a
strictly lower pole order at fixed total grade.

The amount of hopping along each direction can be controlled without
enumerating paths. Freeze the endpoint sources and insert t per horizontal
hop. Under the normalized positive weight at a,b, the exponential moment
of the horizontal hop count N_x has free energy

    lim (2j)⁻¹ log E exp(θ N_x) = log[(a exp θ + b)/(a+b)].

Indeed the numerator is the same positive moment with hopping weights
(a exp θ,b), and the lower bound applies to any fixed nonzero nonnegative
finite source. Exponential Markov bounds imply concentration of N_x/(2j)
at a/(a+b); a fixed threshold c on either side has the binomial relative
entropy upper rate −c log(c/p)−(1−c) log((1−c)/(1−p)), p=a/(a+b).
This constrains the positive highest-pole walk weights. It explains why
a finite number of horizontal hops cannot capture a fixed proportion of
the full uniform-transverse response at arbitrarily deep order.

HardCoreRate136.lean checks the finite spectral test against an eigenvector,
the exact sine addition identity used in the boxes, the finite tilting
inequality, and the ratio of the two exponential rates. Infinite-lattice
spatial embedding, the limit in L and the preprint's coefficient identity
are the written inputs above.
