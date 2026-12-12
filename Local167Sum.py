"""Both label sums with exact integers at t=a/b, compared with all closed ports."""
from itertools import product
from math import prod
import json
from pathlib import Path
from Local167 import Scan
from Gate165 import cube


def coefficient(d,r,a,b):
    P=b**4+6*a*a*b*b+a**4
    M=4*a*b*(b*b+a*a)
    B=b*b-a*a
    V=b**4-a**4
    W=2*a*b*(b*b-a*a)
    k=d.bit_count()
    if not r:
        return P**(3-k)*M**k
    if r&8:
        return V**(3-k)*W**k
    if d==0:
        return P*B**4 if r in (1,2,4) else B**6
    return M*B**4 if k==1 and d==r else 0


def check(shape,a,b):
    torus=Scan(shape)
    N=torus.N
    W=[sum(c*a**k*b**(12-k) for k,c in enumerate(row)) for row in cube(1)]
    # Gate165 has circular bottom and reversed top, little-endian x,y,z here.
    xyz=(0,1,3,2,6,7,5,4)
    def patch(v,i):
        return sum(((v[j]>>i)&1)<<k for k,j in enumerate(xyz))
    def label(r):
        return tuple(sum(((r[u+k]>>i)&1)<<k for k in range(4))
                     for u in (0,4) for i in range(N))
    direct=0
    closed=0
    inner={}
    outer={}
    for z in product(range(1<<N),repeat=8):
        r=torus.tag(z)
        assert not any(torus.tests(r))
        name=label(r)
        inner[name]=r
        if r[3] or r[7]:
            continue
        outer[name]=r
        closed+=1
        direct+=prod(W[patch(p,i)] for p in (z,torus.view(z)) for i in range(N))
    m,n,p=shape
    D=2*(m*n+m*p+n*p-m-n-p)+4
    assert len(inner)==1<<(8*N-D)
    assert len(outer)==1<<(6*N+1-D)
    assert closed==1<<(6*N+1)
    lut=[[coefficient(d,r,a,b) for r in range(16)] for d in range(8)]
    pos=neg=plus=minus=0
    for d,tag in outer.items():
        for u,r in inner.items():
            weight=prod(lut[i][j] for i,j in zip(d,u))
            if not weight:
                continue
            if torus.phase(tag,r):
                neg+=1
                minus+=weight
            else:
                pos+=1
                plus+=weight
    assert 16**(2*N)*direct==(1<<D)*(plus-minus)
    return dict(half_lengths=shape,t=[a,b],closed=closed,outer=len(outer),
                inner=len(inner),positive_sign=pos,negative_sign=neg,
                plus=plus,minus=minus,high_temperature_numerator=direct,
                high_temperature_denominator=b**(24*N))


if __name__=='__main__':
    rows=[check((1,1,1),a,b) for a,b in [(0,1),(1,3),(-2,5)]]
    rows.append(check((2,1,1),1,3))
    print(rows[-1])
    Path(__file__).with_suffix('.json').write_text(json.dumps(rows,indent=2)+'\n')
