"""Direct finite-spin energy-covariance coefficients; separate from the two-line transfer."""
from functools import lru_cache
import json
from pathlib import Path
import numpy as np

STEPS = [(1,0), (0,1)]
ORIGIN = (0,0)

def gap(a,b):
    return abs(a[0]-b[0])+abs(a[1]-b[1])

def independent_energy(n):
    deg = 2*n+2
    @lru_cache(None)
    def partition(sites,bottom,top):
        order={p:1<<i for i,p in enumerate(sites)}
        edges=[order[p]^order[q] for p in sites for q in sites if p<q and gap(p,q)==1]
        rows=np.arange(1<<len(sites))
        bysize=[[m for m in rows if int(m).bit_count()==j] for j in range(len(sites)+1)]
        v=np.zeros((len(rows),deg+1),dtype=object)
        v[sum(order[p] for p in bottom),0]=1
        for k in range(n+1):
            for edge in edges:
                v[:,1:]=v[:,1:]+v[rows^edge,:-1]
            if k==n:
                return v[sum(order[p] for p in top)]
            for j,ix in enumerate(bysize[1:],1):
                if j<=deg:
                    v[ix,j:]=v[ix,:deg+1-j]
                v[ix,:j]=0
    # Rotational symmetry doubles the contribution of the fixed lower x bond.
    start=(1,0)
    board=[(x,y) for x in range(-3,5) for y in range(-3,4)]
    answer=np.zeros(deg+1,dtype=object)
    for d in STEPS:
        for y in board:
            z=(y[0]+d[0],y[1]+d[1])
            # Vertices of both possible assignments spending at most two
            # extra horizontal steps in total. All length-excess <=2
            # contributions to the covariance fit inside this free subgraph.
            possible=set()
            for p,q in ((y,z),(z,y)):
                for a in board:
                    if (gap(ORIGIN,a)+gap(a,p)+gap(start,q)<=2 or
                        gap(start,a)+gap(a,q)+gap(ORIGIN,p)<=2):
                        possible.add(a)
            if not possible:
                continue
            sites=tuple(sorted(possible))
            lo=(ORIGIN,start); hi=(y,z)
            z0=partition(sites,(),())
            den=np.convolve(z0,z0)[:deg+1]
            num=(np.convolve(partition(sites,lo,hi),z0)
                 -np.convolve(partition(sites,lo,()),partition(sites,(),hi)))[:deg+1]
            dividend=[]
            for j in range(deg+1):
                dividend.append(num[j]-sum(dividend[i]*den[j-i] for i in range(j)))
            answer+=2*np.array(dividend,dtype=object)
    expected=[0]*(2*n)+[2,0,10*(n+1)*(2*n+1)]
    assert list(answer)==expected
    return expected[-3:]

if __name__=='__main__':
    rows={n:independent_energy(n) for n in range(1,7)}
    Path(__file__).with_suffix('.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8')
    print(rows)
