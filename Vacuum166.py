"""Exact proof by coefficient arrays of the local physical character formula, all 128 masks."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
from Gate165 import cube,add,mul

# Coordinates x+2*y+4*z of ports 0,...,7 in the circular order.
XYZ = (0,1,3,2,6,7,5,4)
P,M,B,V,W = (1,0,6,0,1),(0,4,0,4),(1,0,-1),(1,0,0,0,-1),(0,2,0,-2)
ZERO=(0,)*13


def power(f,n):
    z=(1,)
    for _ in range(n):
        z=mul(z,f)
    return z


def mix(p,m,k):
    return mul(power(p,3-k),power(m,k))


def flag(s):
    d=0
    for i,x in enumerate(XYZ):
        if s>>i&1:
            d ^= x
    return d


def value(s):
    d=flag(s)
    k=d.bit_count()
    spin=[1-2*((s>>i)&1) for i in range(8)]
    result=add(mix(P,M,k),mix(V,W,k),sum(spin))
    if k==1:
        result=add(result,mul(M,power(B,4)),spin[0]*spin[XYZ.index(d)])
    if not k:
        for i,x in enumerate(XYZ[1:],1):
            coefficient=mul(P,power(B,4)) if x.bit_count()==1 else power(B,6)
            result=add(result,coefficient,spin[0]*spin[i])
    return add(ZERO,result)


def chart(d,a,b,r,c):
    k=d.bit_count()
    indices=sorted(range(3),key=lambda j:1-((d>>j)&1))
    def selected(u):
        x,y,z=[(u>>j)&1 for j in indices]
        if k==0:
            return (a*x)^(b*y)^(r*z)^c
        if k==1:
            l,m,v=y,z,x
        if k==2:
            l,m,v=x^y,z,x
        if k==3:
            l,m,v=x^z,y^z,z
        return ((l^b)&(m^a))^(r*v)^c
    return sum(selected(u)<<i for i,u in enumerate(XYZ))


def main():
    w=cube(1)
    rows=[]
    for d in range(8):
        k=d.bit_count()
        masks=[m for m in range(256) if m.bit_count()%2==0 and flag(m)==d]
        assert len(masks)==16
        for m in masks:
            assert value(m)==tuple(16*s for s in w[m])
        coords=list(product((0,1),repeat=4))
        ordered=[chart(d,*z) for z in coords]
        assert sorted(ordered)==masks
        hist=Counter(w.index(w[m]) for m in masks)
        if d:
            for (a,b,r,c),m in zip(coords,ordered):
                simple=add(mix(P,M,k),mix(V,W,k),4*(1-r)*(1-2*c))
                if k==1:
                    simple=add(simple,mul(M,power(B,4)),1-2*r)
                assert value(m)==add(ZERO,simple)
                assert (m.bit_count()==4)==bool(r)
                for i,x in enumerate(XYZ):
                    assert ((m>>i)^(m>>XYZ.index(x^d)))&1==r
        coeff=[]
        for freq in coords:
            v=ZERO
            for z,m in zip(coords,ordered):
                v=add(v,w[m],(-1)**sum(x*y for x,y in zip(z,freq)))
            if any(v):
                coeff.append(dict(mode=freq, polynomial=v))
        assert len(coeff)==(16,4,3,3)[k]
        rows.append(dict(delta=d, port=XYZ.index(d), weight=k, representatives=hist,
                         masks=ordered, frequencies=coeff))
    Path(__file__).with_suffix('.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8')
    print('128 masks identity, 8 bijective charts, exact Walsh spectra verified.')


if __name__=='__main__':
    main()
