"""Compare independent-plane correlations with raw spin transfer at fixed in-plane t."""
from fractions import Fraction
from itertools import combinations
from math import comb
from functools import cache


def finite_plane(width, height, t, layers):
    count = width*height
    configs = range(1 << count)
    edges = [(i,i+1) for i in range(count) if i%width+1 < width]
    edges += [(i,i+width) for i in range(count-width)]
    # Integer Gibbs weights with a common factor removed.
    def weight(s):
        broken = sum(((s>>i)^(s>>j)) & 1 for i,j in edges)
        return (t.denominator-t.numerator)**broken * (t.denominator+t.numerator)**(len(edges)-broken)
    weights = list(map(weight, configs))
    mass = sum(weights)
    def mask(group):
        return sum(1<<i for i in group)
    moments = [Fraction(sum(w*(-1)**((s&m).bit_count()) for s,w in enumerate(weights)),mass)
               for m in configs]
    pairs = [mask(p) for p in combinations(range(count),2)]
    S = sum(moments[p]**2 for p in pairs)
    P = sum(moments[mask(p)]**2 for p in combinations(range(count),4))
    J = sum(moments[p]*moments[q]*moments[p^q] for p in pairs for q in pairs)
    assert J >= S*S
    # Independent spin basis: propagate polynomials in vertical activity to degree four.
    def seam(d,k):
        return sum((-1)**a * comb(d,a)*comb(count-d,k-a)
                   for a in range(max(0,k-(count-d)), min(d,k)+1))
    factors = [[seam(d,k) for k in range(5)] for d in range(count+1)]
    table = [[w,0,0,0,0] for w in weights]
    for h in range(2,layers+1):
        nxt = [[0]*5 for _ in configs]
        for i in configs:
            for j,src in enumerate(table):
                coeff = factors[(i^j).bit_count()]
                for k in range(5):
                    nxt[i][k] += weights[i]*sum(src[k-a]*coeff[a] for a in range(k+1))
        table = nxt
        d = [Fraction(sum(row[k] for row in table),mass**h) for k in range(5)]
        g = h-1
        assert d[0]==1 and d[1]==d[3]==0 and d[2]==g*S
        assert d[4]-d[2]**2/2 == g*(P-S*S/2)+(g-1)*(J-S*S)
    # Distinguish every seam variable. Test the square-free log cumulant
    # against the pair covariance transfer, without assuming interval factorization.
    steps = layers - 1
    @cache
    def raw(mask):
        v = weights.copy()
        for i in range(steps):
            if mask & (1 << i):
                v = [w*sum(a*factors[(s^r).bit_count()][2] for r,a in enumerate(v))
                     for s,w in enumerate(weights)]
            else:
                total = sum(v)
                v = [w*total for w in weights]
        return Fraction(sum(v), mass**layers)
    @cache
    def cumulant(mask):
        first = mask & -mask
        sub = (mask-1) & mask
        total = raw(mask)
        while sub:
            if sub & first:
                total -= cumulant(sub)*raw(mask^sub)
            sub = (sub-1) & mask
        return total
    c = [moments[p] for p in pairs]
    chi = max(sum(moments[(1<<i)^(1<<j)] for j in range(count)) for i in range(count))
    row_bound = max(sum(moments[p^r]-moments[p]*moments[r] for r in pairs) for p in pairs)
    assert 0 <= row_bound <= chi**2
    v = c.copy()
    for ell in range(1,steps+1):
        coef = sum(a*b for a,b in zip(c,v))
        assert cumulant((1<<ell)-1) == coef
        assert 0 <= coef <= S*chi**(2*(ell-1))
        v = [sum((moments[p^r]-moments[p]*moments[r])*a
                 for r,a in zip(pairs,v)) for p in pairs]
    assert cumulant(5) == 0  # Two marked seams separated by an unmarked seam.
    return S,P,J-S*S


if __name__ == "__main__":
    for dims in [(2,2),(3,2)]:
        for t in [Fraction(1,3),Fraction(1,2)]:
            print(dims,t,*finite_plane(*dims,t,5))
