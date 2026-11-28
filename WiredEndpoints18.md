# Finite pasts that enclose both endpoint correlations

Consider free zero-field ferromagnetic nearest-neighbour Ising, K≥0, t=tanh K, and the insertion order (z,y,x,d), d=x,y,z. For i=x,y let c_i be the source correlation for the bond (0,e_i) just before its insertion. Write g(s)=log(1+ts). The pressure formula is p=log2+3log cosh K+g(c_x)+g(c_y).

At the same cut in the **full** cube D_R=[−R,R]^3 take c_i^− with free boundary and c_i^+ with all spins on the outer vertex boundary fixed to +. On the free side one can delete future leaves to recover the half box of PastRadius18.md. On the pinned side one must not pin the whole top z=0. Even a positive-z leaf pinned on the actual exterior can act as a field (notably at R=1). All claims below use R≥1.

## Domain comparison

For finite F⊆D and endpoint pair in F, the free correlation at a fixed chronological cut increases with D, by the second Griffiths–Kelly–Sherman inequality on adding couplings. The pinned one decreases with D. To see the latter, start with the larger past and increase auxiliary ferromagnetic couplings tying together all boundary spins of F. With the original boundary of D pinned, pair correlation is nondecreasing by GKS, including this bond-limit operation. When all spins on the boundary of F have one common sign, conditioned on that sign the interior and exterior factor. The interior even observable has the same expectation for either sign by spin flip; if a pin of D is in F it is already on F's boundary. What remains for the pair is exactly the smaller pinned correlation. The same argument starting with an arbitrary larger free past bounds its correlation by the pinned value for F. Thus c_i^− ≤ c_i ≤ c_i^+. Paper input: Kelly and Sherman, General Griffiths’ Inequalities on Correlations in Ising Ferromagnets (1968), https://doi.org/10.1063/1.1664600 .

## An upper bound on the width between the two directly computable endpoints

Put N=R+1. In the full open cube Q=[0,N−1]^3 insert all bonds in their chronological order. At any x- or y-insertion translate the tail to 0. Then Q⊆D_R and translation preserves order. The excess of the pinned log insertion over the free insertion in Q is at least Δ_i=g(c_i^+)−g(c_i^−) in D_R. For z-insertions the excess is nonnegative. This holds even for tails on the box boundary. There are M=N²(N−1) insertions in each direction. The sum of all pinned-minus-free increments is log(Z_pin^norm/Z_free^norm), with initial spin probabilities normalized in both ensembles and the same cosh factors. Hence

M(Δ_x+Δ_y) ≤ log[2^B Prob_Q(all boundary spins +)], B=N³−(N−2)³.

Probability refers to the final open, all-bonds, free-boundary Q. The first boundary spin is + with probability 1/2. For each subsequent boundary site, given *all* the other spins, the conditional mean is tanh(K Σ neighbour spins) ≤ tanh(5K) since its degree is at most five. The same upper bound holds after averaging over still-unrevealed spins, conditional on the already revealed ones. Therefore

0 ≤ p_R^+−p_R^− = Δ_x+Δ_y ≤ [(B−1)/M] log(1+tanh(5K)) ≤ 6 log(1+tanh(5K))/(R+1).

Here p_R^±=log2+3 log cosh K+Σ_i g(c_i^±). For K>0 each actual interval c_i^+−c_i^− is at most (1+t)/t times this bound, and each side bounds the true endpoint. K=0 is direct (at R=1 the + boundary may include one endpoint, but the origin is independent). The complementary free-side-only argument in PastRadius18.md gives a substantially better constant and the uniform free-side correlation error ≤6/(R+1). The exponent is an upper-bound rate and has not been shown optimal. No numerical value of the critical coupling is used in the proof.

WiredEndpoints18.lean checks surfaceBudget (sum of domain comparisons), pin_budget (product of conditional probabilities), cube_ratio, and undoLog. GKS, the spin conditionals, the boundary pin limit and the physical partition-function arguments above are paper proofs. WiredEndpoints18.py implements exact two-spin marginalization in a finite graph by eliminating spin variables. Reports for K=0.221654626 use rational endpoints for exp(2K), GKS and outward rounding. At t=9/41 it also checks all 54 insertion comparisons for the 3×3×3 cube and the total probability budget. At R=2 and K=0.221654626 the direct enclosures are x∈[0.031598626,0.109690624], y∈[0.017810905,0.066876707]. These small radii demonstrate the enclosure; the asymptotic bound does not require extrapolating them.
