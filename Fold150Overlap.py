"""Exact two-replica and direct integer transfer tests. exp(K)=5/4."""
from fractions import Fraction as Q
from pathlib import Path
from math import gcd
import json


def model(points,a,b,c,d):
    n=len(points)
    sites={v:i for i,v in enumerate(points)}
    edges=[(i,sites[u]) for (x,y),i in sites.items() for u in [(x+1,y),(x,y+1)] if u in sites]
    masks=[(1<<sites[a])|(1<<sites[b]),(1<<sites[c])|(1<<sites[d])]
    G=((1<<n)-1)^masks[0]
    return n,edges,masks,G


def hweight(x,edges):
    m=sum(((x>>i)^(x>>j))&1 for i,j in edges)
    return 25**(len(edges)-m)*16**m


def advance(f,n,edges):
    x=[v*hweight(i,edges) for i,v in enumerate(f)]
    for j in range(n):
        x=[25*v+16*x[i^(1<<j)] for i,v in enumerate(x)]
    return x


def direct(f,edges,masks,G):
    n=f.__len__().bit_length()-1
    common=[e for e in edges if ((G>>e[0])^(G>>e[1]))&1==0]
    H=[hweight(i,common)*20**(len(edges)-len(common))*f[i]*f[i^G] for i in range(1<<n)]
    def corr(u):
        return sum((-1 if (i&u).bit_count()%2 else 1)*w for i,w in enumerate(H))
    for j in range(n):
        for k in range(j):
            if ((G>>j)^(G>>k))&1:assert corr((1<<j)|(1<<k))==0
    A,B=masks
    return [corr(u) for u in [0,A,B,A^B]]


def overlap(n,edges,masks,G):
    # Two-color spin sum at depth 1. Only edges of equal color survive.
    all_edges=[(i,j,20) for i,j in edges]+[(i+n,j+n,400) for i,j in edges]+[
        (i,i+n,400) for i in range(n)]
    total=[0]*4
    A,B=masks
    for colors in range(G,1<<(2*n),1<<n):
        d=1
        parts=[[],[]]
        for i,j,scale in all_edges:
            u=(colors>>i)&1
            if u!=(colors>>j)&1:
                d*=scale
            else:
                parts[u].append((i,j,scale))
        def inside(color,src):
            pos=[i for i in range(2*n) if ((colors>>i)&1)==color]
            z,g=0,0
            for y in range(1<<len(pos)):
                x=sum(((y>>j)&1)<<i for j,i in enumerate(pos))
                w=1
                for i,j,scale in parts[color]:
                    same=not (((x>>i)^(x>>j))&1)
                    w*=(25 if same else 16)**(1 if scale==20 else 2)
                z+=w
                g+=(-w if (x&src).bit_count()%2 else w)
            return z,g
        p,a=inside(0,A)
        m,b=inside(1,B)
        for j,x in enumerate([p*m,a*m,p*b,a*b]): total[j]+=d*x
    return total


def check(data,depth,check_overlap=False):
    n,edges,masks,G=data
    f=[1]*(1<<n)
    results={}
    for i in range(1,depth+1):
        f=advance(f,n,edges)
        current=direct(f,edges,masks,G)
        if i==1 and check_overlap:
            assert current==overlap(n,edges,masks,G)
        if i in [1,depth]:
            u,a,b,c=current
            assert min(a,b)>0 and c>=0 and a*b>u*c
            x,y,z=[Q(v,u) for v in (a,b,c)]
            odds=((1+z)**2-(x+y)**2)/((1-z)**2-(x-y)**2)
            assert 0<odds<1
            row={'xy_minus_z':float(x*y-z),'quartic_odds_ratio':float(odds)}
            if check_overlap:
                row['defect_fraction']=str(x*y-z)
                removed=[e for e in edges if (1<<e[0])|(1<<e[1])!=masks[0]]
                w,p,q,r=direct(f,removed,masks,G)
                t=Q(9,41)
                assert y==(q+t*r)/(w+t*p)<Q(q,w)
                row['loss_after_bond_insertion']=float(Q(q,w)-y)
            results[i]=row
        g=gcd(*f)
        f=[v//g for v in f]
    return results


if __name__=='__main__':
    rect=[(i,j) for i in (-1,0) for j in (-1,0,1)]
    out={'exp_K':'5/4','t':'9/41',
         '2x3':check(model(rect,(-1,0),(0,0),(0,1),(0,-1)),4,True)}
    for L in range(1,5):
        points=[(i,0) for i in range(-L,L+1)]+[(0,j) for j in range(-L,L+1) if j]
        if L==1:points=[(i,j) for i in range(-1,2) for j in range(-1,2)]
        label='3x3' if L==1 else 'cross_'+str(L)
        out[label]=check(model(points,(-L,0),(L,0),(0,L),(0,-L)),3)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    for name,v in list(out.items())[2:]:print(name,[x['xy_minus_z'] for x in v.values()])
