"""Independent contact test on two genuine cubic lattice quotients.
Evaluate tanh K = 2/11 in Z/2^9. Compare full spin enumeration and
free resolvents with at most two paid events. No fitted coefficients.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod

z = Fraction(2,11)
precision = 9
mod = 1 << precision
u = z*z
q = (1+u)*(1+6*u+u*u)*(1+14*u+u*u)
alpha = z*(1+16*u+46*u**2+16*u**3+u**4)/q
beta = -2*z**3/((1+u)*(1+14*u+u*u))
gamma = 16*z**5/q

def red(x):
    return x.numerator * pow(x.denominator, -1, mod) % mod

dirset = range(6)
T = {s: red(c) for j,c in [(1,alpha),(3,beta),(5,gamma)]
     for s in combinations(dirset,j)}
bulk = [(s,w) for s,w in T.items() if len(s)>1 and w]
collision = Counter()
for a, x in T.items():
    for b, y in T.items():
        collision[tuple(sorted(set(a)^set(b)))] -= x*y
collision = [(s,w%mod) for s,w in collision.items() if w%mod]
assert all(w % 8 == 0 for s,w in bulk+collision)

def test(name, nbr):
    N = len(nbr)
    edges = [(x,nbr[x][i]) for x in range(N) for i in range(0,6,2)]
    assert all(nbr[nbr[x][i]][i^1]==x for x in range(N) for i in dirset)
    def walk(x):
        cur = Counter({x:1})
        res = [0]*N
        for _ in range(precision):
            new = Counter()
            for i,a in cur.items():
                res[i]=(res[i]+a)%mod
                for j in nbr[i]:
                    new[j] = (new[j] + red(alpha)*a)%mod
            cur = new
        assert not any(cur.values())
        return res
    W = [walk(x) for x in range(N)]

    @lru_cache(None)
    def ans(labels, k):
        # No duplicate cancellation on the external list.
        if not labels:
            return 1
        x, S = labels[0], labels[1:]
        val = 0
        for y, g in enumerate(W[x]):
            if not g:
                continue
            contact = S.count(y)%2
            if contact:
                i = S.index(y)
                rest = S[:i]+S[i+1:]
                val += g * ans(rest, k)
                if k:
                    for D,w in collision:
                        if (g*w)%mod:
                            vals = tuple(nbr[y][i] for i in D)
                            val += (g*w)*ans(vals+rest,k-1)
            if k:
                for D,w in bulk:
                    if (g*w)%mod:
                        vals = tuple(nbr[y][i] for i in D)
                        val += (g*w)*ans(vals+S,k-1)
        return val%mod

    queries = [(),(0,1),(0,2),(0,0),(0,0,0,1),(0,1,0,0),
               (0,2,1,3),(0,0,0,0),(0,1,2,2,3,3)]
    sums = Counter()
    for spin in product((-1,1),repeat=N):
        wt = prod(11+2*spin[i]*spin[j] for i,j in edges)
        for S in queries:
            sums[S] += wt*prod(spin[i] for i in S)
    assert sums[()]!=0
    for S in queries:
        direct = red(Fraction(sums[S],sums[()]))
        layers = [ans(S,k) for k in range(3)]
        assert all((direct-a) % (8**(k+1)) == 0 for k,a in enumerate(layers)), (S,direct,layers)
        print(name,S,layers,direct)
    assert any(ans(S,1)!=ans(S,2) for S in queries)
    ans.cache_clear()

if __name__ == "__main__":
    # Two parallel edges in each axial pair on the 2x2x2 torus.
    test("torus", [[x^d for d in (1,1,2,2,4,4)] for x in range(8)])
    # Translation quotient by the kernel of (i,j,k) -> i+2j+3k mod 7.
    test("screw", [[(x+d)%7 for d in (1,-1,2,-2,3,-3)] for x in range(7)])
