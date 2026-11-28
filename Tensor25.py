"""Independent full-spin and column-bond audits of a 2 by (m+1) by 2 free box."""
from collections import Counter
from fractions import Fraction as Q
from math import exp, log


def layer(m):
    n = m+1
    edges = [(i, n+i) for i in range(n)]
    edges += [(j*n+i, j*n+i+1) for j in range(2) for i in range(m)]
    faces = [(i, i+1, n+i, n+i+1) for i in range(m)]
    return edges, faces


def brute(m):
    edges, _ = layer(m)
    n = 2*(m+1)
    graph = edges + [(a+n,b+n) for a,b in edges] + [(i,i+n) for i in range(n)]
    return Counter(sum(((s>>a ^ s>>b)&1)==0 for a,b in graph) for s in range(1<<(2*n)))


def sectors(m):
    edges, faces = layer(m)
    counts = Counter()
    for eta in range(1<<(2*(m+1))):
        active = sum(((eta>>i ^ eta>>j)&1)==0 for i,j in edges)
        gates = tuple(len({eta>>i&1 for i in f})==1 for f in faces)
        counts[eta.bit_count(), active, gates] += 1
    return counts


def reconstructed(m, x, counts, exact=True):
    n = 2*(m+1)
    edges = 3*m+1
    u = (x*x-1)/(x*x+1)
    total = 0
    for (plus, active, gates), multiplicity in counts.items():
        a,b = 1,0
        for g in gates:
            a,b = a+b,g*(u**4*a+(u**2 if exact else u**4)*b)
        total += multiplicity*2**n*x**(plus+edges-active)*((1+x*x)/2)**active*(a+b)
    return total


if __name__=='__main__':
    for m in (1,2,3):
        hist, counts = brute(m), sectors(m)
        degree = max(hist)
        for i in range(1, degree+2):
            x = Q(i)
            assert reconstructed(m,x,counts) == sum(c*x**k for k,c in hist.items())
        x = exp(2*0.221654626)
        gain = log(reconstructed(m,x,counts)/reconstructed(m,x,counts,False))/(4*(m+1))
        print(f'{m=} {degree=} exact integer checks={degree+1} pressure gain={gain:.12g}')
