"""Six-spin independent-block trial, seam feedback, and exact rational Collatz tests."""
import math
from itertools import product

import numpy as np


def tube(spins, edges, coupling):
    energy = sum(spins[:, i] * spins[:, j] for i, j in edges)
    weight = np.exp(coupling * energy)
    transfer = weight[:, None] * np.exp(coupling * (spins @ spins.T))
    sym = transfer * np.sqrt(weight[None, :] / weight[:, None])
    val, vec = np.linalg.eigh(sym)
    state = abs(vec[:, -1])
    return transfer, val[-1], state, state / np.sqrt(weight)


old = np.array(list(product([-1, 1], repeat=4)))
new = np.array(list(product([-1, 1], repeat=2)))
full = np.array([list(x) + list(y) for x in old for y in new])
edges4 = [(0, 1), (1, 2), (2, 3), (3, 0)]
edges2 = [(0, 1)]
edges6 = edges4 + [(4, 5), (1, 4), (2, 5)]
for K in [0.221654626, math.log(14/9) / 2]:
    t = math.tanh(K)
    T4, lam4, s4, left4 = tube(old, edges4, K)
    T2, lam2, s2, left2 = tube(new, edges2, K)
    T6, lam6, _, _ = tube(full, edges6, K)
    columns4 = left4[:, None] * T4 / (lam4 * left4[None, :])
    columns2 = left2[:, None] * T2 / (lam2 * left2[None, :])
    predict = np.ones((16, 4))
    for i,j in [(1,0), (2,1)]:
        predict += t * np.outer(old[:,i] @ columns4, new[:,j] @ columns2)
    p4 = old[:,1]*old[:,2]
    p2 = new[:,0]*new[:,1]
    predict += t**2 * np.outer(p4 @ columns4,p2 @ columns2)
    prod = np.kron(left4,left2)
    ratio = ((prod @ T6) / prod).reshape(16,4)
    np.testing.assert_allclose(ratio,predict * (math.cosh(K)**2*lam4*lam2))
    ray = lam4*lam2*math.cosh(K)**2*(1+t*t*(p4 @ s4**2)*(p2 @ s2**2))
    print('K',K,'lambda6, Rayleigh, product Collatz',lam6,ray,ratio.min(),ratio.max())

# q=9/14. T_phys = exp(13K)/14^13 times this exact integer matrix.
# Convert only the initial product trial to integers; the proof accepts any positive trial.
w = [max(1,round(x*10**9)) for x in prod/prod.max()]
M = []
for x in full:
    cross = sum(x[i]!=x[j] for i,j in edges6)
    entries = []
    for y in full:
        k = int(cross+np.count_nonzero(x != y))
        entries.append(9**k*14**(13-k))
    M.append(entries)
from fractions import Fraction
for n in range(9):
    nxt = [sum(w[i]*M[i][j] for i in range(64)) for j in range(64)]
    if n in (0,2,4,8):
        qs = [Fraction(a,b*14**13) for a,b in zip(nxt,w)]
        low,high=min(qs),max(qs)
        print('integer certificate, n, outward bounds times 1e12 for exp(-13K)*lambda6',
              n,int(low*10**12),-((-high*10**12)//1))
    w=nxt
