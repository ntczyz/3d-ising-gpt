"""Explicit free bits for the 3-face sector kernel. Each integer is one row
of the generator matrix. Bit t is the vertex value of basis vector t.
"""
from itertools import product
from functools import reduce
from operator import xor
import json
from pathlib import Path


def rank(rows):
    bases={}
    for r in rows:
        while r:
            pivot=r.bit_length()-1
            if pivot not in bases:
                bases[pivot]=r
                break
            r ^= bases[pivot]
    return len(bases)


def grid(shape):
    return product(*map(range,shape))


def generators(shape):
    m,n,p=shape
    names=[]
    def fresh(label):
        value=1<<len(names)
        names.append(label)
        return value
    def planes(tag):
        return ({(i,j): 0 if tag=='h' and i==j==0 else fresh([tag,'xy',i,j])
                 for i,j in grid((m,n))},
                {(j,k): 0 if k==0 else fresh([tag,'yz',j,k])
                 for j,k in grid((n,p))},
                {(k,i): 0 if k==0 or i==0 else fresh([tag,'zx',k,i])
                 for k,i in grid((p,m))})
    a,b,c=planes('g')
    d,e,f=planes('h')
    alpha,beta,gamma=[fresh(['wind',s]) for s in 'xyz']
    def h(i,j,k):
        return d[i,j]^e[j,k]^f[k,i]
    coords={}
    for i,j,k in grid(shape):
        i0,j0,k0=(i-1)%m,(j-1)%n,(k-1)%p
        g=a[i,j]^b[j,k]^c[k,i]
        bx=a[i,j]^a[i0,j]^h(i,j,k)^h(i0,j,k)^(alpha if not i else 0)
        by=b[j,k]^b[j0,k]^h(i,j,k)^h(i,j0,k)^(beta if not j else 0)
        bz=c[k,i]^c[k0,i]^h(i,j,k)^h(i,j,k0)^(gamma if not k else 0)
        for r,s,t in grid((2,2,2)):
            coords[2*i+r,2*j+s,2*k+t]=g^(0 if r else bx)^(0 if s else by)^(0 if t else bz)
    return names,coords


def check(shape):
    m,n,p=shape
    N=8*m*n*p
    dim=2*(m*n+m*p+n*p-m-n-p)+4
    side=tuple(2*w for w in shape)
    names,G=generators(shape)
    assert len(names)==dim==rank(G.values())
    rows=[]
    corners=list(grid((2,2,2)))
    indexes={x:i for i,x in enumerate(grid(side))}
    for d in (0,1):
        for x in grid(shape):
            points=[tuple((2*j+d+k)%L for j,k,L in zip(x,b,side)) for b in corners]
            for i in (None,0,1,2):
                selected=[v for b,v in zip(corners,points) if i is None or b[i]]
                rows.append(sum(1<<indexes[v] for v in selected))
                assert not reduce(xor,(G[v] for v in selected))
    rowrank=rank(rows)
    assert N-rowrank==dim
    flags=rowrank-(2*m*n*p-1)
    assert flags+dim==6*m*n*p+1
    out=dict(half=shape,vertices=N,dimension=dim,constraint_rank=rowrank,
             sector_rank=flags,plane_dimension=(dim-2)//2)
    if shape==(2,2,2):
        out.update(labels=names,vertex_rows_in_xyz_lexicographic_order=[hex(G[v]) for v in indexes])
    return out


if __name__=='__main__':
    boxes=list(product(range(2,6),repeat=3))+[(2,6,11),(8,7,6),(12,12,12),(1,1,1),(1,2,7)]
    results=[check(box) for box in boxes]
    Path(__file__).with_suffix('.json').write_text(json.dumps(results,indent=1)+'\n')
    for r in results:
        if len(set(r['half']))==1:
            print(r['half'],r['dimension'],r['sector_rank'])
