"""Even-edge transfer for adjacent half-density diamond chains at rational tanh K.

No visible-visible bonds are assigned. External chains are omitted. The glued
strip therefore supplies a positive subseries of the full high-temperature sum.
"""
from fractions import Fraction
from math import log
import numpy as np

D = [(1,0,0), (0,1,0), (0,0,1)]
def plus(p,q): return tuple(a+b for a,b in zip(p,q))
def minus(p,q): return tuple(a-b for a,b in zip(p,q))
def hidden(n,offset):
    centre = plus(offset,tuple((n+2-i)//3 for i in range(3)))
    sites = {centre}
    if n%2 == 0:
        sites.add(plus(minus(centre,D[(n-1)%3]),D[n%3]))
    return sites

OFF = [(0,0,0),(2,-1,-1)]
def boundary(n,off):
    return ({plus(p,d) for p in hidden(n-1,off) for d in D} |
            {minus(p,d) for p in hidden(n+1,off) for d in D}) - hidden(n,off)
def shared(n):
    return boundary(n,OFF[0]) & boundary(n,OFF[1])
def sites(n,ids):
    return sorted(shared(n).union(*(hidden(n,OFF[i]) for i in ids)))
def mask_list(n):
    return [s for s in range(1<<n) if s.bit_count()%2 == 0]
def slice_data(n,ids):
    left,right = sites(n,ids),sites(n+1,ids)
    edges = [(i,j) for i,x in enumerate(left) for j,y in enumerate(right)
             if minus(y,x) in D and (x not in shared(n) or y not in shared(n+1))]
    return left,right,edges
def period(ids,t):
    mat = np.eye(len(mask_list(len(sites(0,ids)))),dtype=object)
    scale = 1
    for n in range(6):
        left,right,edges = slice_data(n,ids)
        ls,rs = mask_list(len(left)),mask_list(len(right))
        # Each term uses or omits the last edge. Both endpoint parities flip.
        terms = [(0,0,0)]
        for i,j in edges:
            terms += [(a^(1<<i),b^(1<<j),k+1) for a,b,k in terms]
        m = len(edges)
        table = np.zeros((1<<len(left),1<<len(right)),dtype=object)
        ws = [t.numerator**k*t.denominator**(m-k) for k in range(m+1)]
        for a,b,k in terms:
            table[a,b] += ws[k]
        mat = mat @ table[np.ix_(ls,rs)]
        scale *= t.denominator**m
    return mat,scale
def perron_bracket(ids,t):
    mat,scale = period(ids,t)
    # Strict positivity also identifies the open-strip exponential growth.
    assert (mat>0).all()
    v = np.ones(len(mat),dtype=object)
    for _ in range(12):
        v = mat @ v
    ratios = [Fraction(a,b*scale) for a,b in zip(mat@v,v)]
    return min(ratios),max(ratios)
def cut_count(width):
    # Integer transverse labels of a vertex are its first two key coordinates.
    cut = 0
    for chosen in D:
        for u in range(width):
            for v in range(width):
                for e in D:
                    u1,v1 = u+e[0]-chosen[0],v+e[1]-chosen[1]
                    cut += not (0<=u1<width and 0<=v1<width)
    return cut
if __name__=='__main__':
    t = Fraction(9,41)
    bounds = [perron_bracket(ids,t) for ids in [[0,1],[0],[1]]]
    (l,u),(la,ua),(lb,ub) = bounds
    lo,hi = l/(ua*ub),u/(la*lb)
    assert Fraction("1.00881049472") < lo <= hi < Fraction("1.00881049474")
    print("frontier sizes", [len(sites(n,[0,1])) for n in range(6)])
    print("pair radius",float(l),float(u))
    print("pair/split radius",float(lo),float(hi))
    print("packing gain per site",log(float(lo))/36,log(float(hi))/36)
    for width in range(1,25):
        assert cut_count(width)==8*width-2
