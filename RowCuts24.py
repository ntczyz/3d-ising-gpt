"""Exact integer half-domain sums at e^K=5/4, and symbolic cut multiplicities."""
from collections import Counter
from itertools import product
from math import log


def plane(shape, R):
    return [(x,y) for x,y in product(range(-R,R+1), repeat=2)
            if shape == "box" or abs(x)+abs(y)<=R]


def cuts(pts, label):
    points=set(pts)
    cut=Counter()
    for x,y in pts:
        for q in [(x+1,y),(x,y+1)]:
            if q in points and label(x,y)!=label(*q):
                assert abs(label(x,y)-label(*q))==1
                cut[min(label(x,y),label(*q))]+=1
    return [cut[i] for i in sorted(cut)]


def exact(shape,R):
    base=plane(shape,R)
    coords=[(x,y,z) for z in range(R+1)
            for x,y in plane(shape,R if shape=="box" else R-z)]
    n=len(base)
    def edges(surface):
        return [(i,j) for i,p in enumerate(coords) for j,q in enumerate(coords[:i])
                if (p[2]==q[2]==0)==surface and sum(abs(a-b) for a,b in zip(p,q))==1]
    def weights(es,a,b):
        return [a**(len(es)-k)*b**k for k in range(len(es)+1)]
    def disagreements(m,es):
        return sum(((m>>i)^(m>>j))&1 for i,j in es)
    e,f=edges(True),edges(False)
    u,v=weights(e,5,4),weights(f,25,16)
    surf=[u[disagreements(s,e)] for s in range(1<<n)]
    W=[0]*(1<<n)
    for m in range(1<<len(coords)):
        s=m%len(W)
        W[s]+=surf[s]*v[disagreements(m,f)]
    volume=2*len(coords)-n
    full=sum(w*w for w in W)
    for name,lab in [('axis',lambda x,y:y),('diagonal',lambda x,y:x+y)]:
        masks=[sum(1<<i for i,p in enumerate(base) if lab(*p)==key)
               for key in sorted({lab(*p) for p in base})]
        ww=cuts(base,lab)
        total=0
        for changes in product((0,1),repeat=len(ww)):
            flip=0
            sign=0
            for k,change in enumerate(changes):
                sign^=change
                if sign: flip|=masks[k+1]
            A=sum(w*W[i^flip] for i,w in enumerate(W))
            M=sum(a*b for a,b in zip(changes,ww))
            assert A*41**M <= full*40**M  # sech(log(5/4)) = 40/41
            total+=A
        print(shape,R,name,'corrected residual/site',log(total/full)/volume)


if __name__=='__main__':
    for R in range(1,33):
        for shape in ('octa','box'):
            p=plane(shape,R)
            a=cuts(p,lambda x,y:y)
            d=cuts(p,lambda x,y:x+y)
            if shape=='octa':
                assert a==list(range(1,2*R,2))+list(range(2*R-1,0,-2)) and d==[2*R]*(2*R)
            else:
                assert a==[2*R+1]*(2*R) and d==list(range(2,4*R+1,2))+list(range(4*R,0,-2))
    for shape,R in [('octa',1),('octa',2),('box',1)]:
        exact(shape,R)
