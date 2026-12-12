"""All sectors B=101, A in {101,100}. Direct constraints and physical-spin test."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
import json


def grid(shape):
    return product(*map(range,shape))


def kernel(rows,N):
    piv={}
    for r in rows:
        while r:
            i=r.bit_length()-1
            if i not in piv:
                piv[i]=r
                break
            r^=piv[i]
    col=[]
    for j in range(N):
        if j not in piv:
            v=1<<j
            for i,r in sorted(piv.items()):
                if (r&v).bit_count()%2:
                    v|=1<<i
            col.append(v)
    return col


def formula(shape,w):
    m,n,p=shape
    D=2*(m*n+m*p+n*p-m-n-p)+4
    R=(m-1)*(n-1)*p+m+n-2
    c=(w+1/w)/2
    s=(w-1/w)/2
    core=((1+c**p)**m+(1-c**p)**m)/2
    if m%2==0:
        core+=((c**m+s**m)**p+(c**m-s**m)**p)/2-c**(m*p)
    return 2**(D+R)*(core/2**(m-1))**n


def constraints(shape):
    sides=tuple(2*a for a in shape)
    pts=list(grid(sides))
    bits={x:1<<i for i,x in enumerate(pts)}
    def pos(i,j,k):
        return bits[(i%sides[0],j%sides[1],k%sides[2])]
    rows,extra=[],[]
    for c in (0,1):
        for i,j,k in grid(shape):
            for h in (None,0,1,2):
                mask=sum(pos(2*i+c+x,2*j+c+y,2*k+c+z) for x,y,z in grid((2,2,2))
                         if h is None or (x,y,z)[h])
                (extra if c==0 and h==2 else rows).append(mask)
    coeff={(i,j,k,y):pos(2*i,2*j+y,2*k)^pos(2*i+1,2*j+y,2*k)
           for i,j,k in grid(shape) for y in (0,1)}
    return pts,rows,extra,coeff


def test(shape,exhaust=False):
    m,n,p=shape
    pts,rows,extra,coeff=constraints(shape)
    N=len(pts)
    d=2*(m*n+m*p+n*p-m-n-p)+4
    r=(m-1)*(n-1)*p+m+n-2
    cols=kernel(rows,N)
    assert len(cols)==d+r
    assert len(kernel(rows+extra,N))==d
    pdim=n*((m-1)*p+m)
    assert len(kernel(rows+list(coeff.values()),N))==len(cols)-pdim
    for v in cols:
        H={key:(v&z).bit_count()%2 for key,z in coeff.items()}
        for j in range(n):
            D=[H[i,j,0,0]^H[i,(j-1)%n,0,1] for i in range(m)]
            assert sum(D)%2==0
            parity=sum(H[i,j,0,0] for i in range(m))%2
            for k in range(1,p):
                assert [H[i,j,k,0]^H[i,(j-1)%n,k,1] for i in range(m)]==D
                assert sum(H[i,j,k,0] for i in range(m))%2==parity
    data=dict(half=shape,sector_rank=r,spin_dim=d+r,projection_dim=pdim,
              Z_at_exp4K_2=str(formula(shape,Q(2))))
    if exhaust:
        state=sum(1<<i for i,(x,y,z) in enumerate(pts) if y%2==0 and x%2==z%2)
        sides=[2*m,2*n,2*p]
        shifts=[]
        for axis,L in enumerate(sides):
            stride=prod(sides[axis+1:])
            low=sum(1<<i for i,x in enumerate(pts) if x[axis]==0)
            shifts.append((stride,(L-1)*stride,low))
        counts=Counter()
        for j in range(1<<len(cols)):
            if j:
                state^=cols[(j&-j).bit_length()-1]
            broken=sum((state^(((state&~low)>>step)|((state&low)<<top))).bit_count()
                       for step,top,low in shifts)
            energy=3*N-2*broken
            assert energy%4==0
            counts[energy//4]+=1
        # The numerator after multiplying by w^(mnp) has degree <=2mnp.
        # Compare at more than that many distinct rational w = exp(4K).
        for j in range(1,2*m*n*p+3):
            w=Q(j,m*n*p+1)
            assert sum(c*w**e for e,c in counts.items())==formula(shape,w)
        data.update(histogram=dict(sorted(counts.items())),exp4K_tests=2*m*n*p+2)
    return data


if __name__=='__main__':
    items=[test(s,True) for s in ((2,2,2),(3,2,1),(2,3,1))]
    items.extend(test(s) for s in ((3,2,2),(4,2,3),(3,4,5),(4,4,4),(5,5,5),(6,5,4)))
    print(items[:3])
    Path(__file__).with_suffix('.json').write_text(json.dumps(items,indent=2)+'\n')
