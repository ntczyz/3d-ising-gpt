"""Exact power enclosures on the one-star and two-star comparison graphs."""
from fractions import Fraction
from math import comb

def starpair():
    # Black 0..2 have white neighbors 6..9, black 3..5 have 8..11.
    return [(i,j) for i in range(6) for j in
            (range(6,10) if i<3 else range(8,12))]


def enclose(n,edges,a,b):
    count = 1 << n
    cuts = [sum(((s>>i)^(s>>j))&1 for i,j in edges) for s in range(count)]
    diag = [a**e*b**(len(edges)-e) for e in cuts]
    denom = b**(n+len(edges))
    def transfer(v):
        w = [x*y for x,y in zip(v,diag)]
        for i in range(n):
            k = 1 << i
            for start in range(0,count,2*k):
                for j in range(start,start+k):
                    x,y = w[j],w[j+k]
                    w[j],w[j+k] = b*x+a*y,a*x+b*y
        return w
    v = [1]*count
    for _ in range(60):
        w = transfer(v)
        scale = max(w)
        v = [1+10**20*x//scale for x in w]
    ratios = [Fraction(x,y*denom) for x,y in zip(transfer(v),v)]
    return min(ratios),max(ratios)


if __name__=='__main__':
    for a,b in [(9,14),(1,3),(4,5)]:
        l,h = enclose(12,starpair(),a,b)
        u,v = enclose(8,[(i,j) for i in range(4) for j in range(4,8)],a,b)
        sign = 'pair smaller' if h**2<u**3 else 'pair larger' if l**2>v**3 else 'undetermined'
        print(a,b, float(l),float(h),float(u),float(v),sign)
