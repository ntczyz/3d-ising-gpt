"""Enumerate source polynomials of actual one-slab lexicographic pasts."""
from collections import Counter
import sympy as sp

def graph(w,x,orientation):
    # Bottom two rows 0,...,2w-1. Top layer uses the same index plus 2w.
    n=2*w
    bottom=[(i,i+1) for i in range(n) if i%w<w-1]+[(i,i+w) for i in range(w)]
    horizontal=[(n+i,n+j) for i,j in bottom
                if i<x or (i==x and orientation=='y' and j==i+1)]
    target=(n+x,n+x+(1 if orientation=='x' else w))
    use=set(target)|{i for e in horizontal for i in e}
    edges=bottom+[(i-n,i) for i in sorted(use)]+horizontal
    return edges,target

def polynomials(edges,target):
    counts=Counter({(0,0):1})
    for p,q in edges:
        b=1<<p|1<<q
        counts+=Counter({(s^b,k+1):v for (s,k),v in counts.items()})
    t=sp.Symbol('t')
    def poly(s):return sum(counts[s,k]*t**k for k in range(len(edges)+1))
    return poly(1<<target[0]|1<<target[1]),poly(0)

if __name__=='__main__':
    t=sp.Symbol('t')
    for orient in 'xy':
        results=[]
        for w,x in ((2,0),(3,0),(3,1)):
            es,p=graph(w,x,orient)
            n,d=polynomials(es,p)
            results.append((n,d))
            print(w,x,orient,'edges',es,'target',p,'numerator',n,'denominator',d)
        for (n,d),(N,D) in zip(results,results[1:]):
            print('cross-product increment',sp.factor(N*d-n*D))
