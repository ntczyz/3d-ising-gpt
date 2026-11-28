"""Exact finite-box second differences for nearest-neighbor defect coefficients.
Box partition polynomials use aligned exterior spins; values are integers."""
from functools import cache
from itertools import product
from math import prod
from CubeLT130 import cut_tables

def calculate(p):
    @cache
    def positive_box(dims):
        a,b,c=dims
        internal,rim=cut_tables(b,c)
        area=b*c
        n=1<<area
        bits=a*area+1
        keep=(1<<(bits*(p+1)))-1
        pad=(1<<bits)-1
        row=[internal[i]+rim[i] for i in range(n)]
        ends=[i.bit_count() for i in range(n)]
        f=[(1<<((e+t)*bits)) & keep for e,t in zip(row,ends)]
        for _ in range(1,a):
            for i in range(area):
                gap=1<<i
                for j in range(0,n,2*gap):
                    for k in range(j,j+gap):
                        x,y=f[k],f[k+gap]
                        f[k]=(x+(y<<bits))&keep
                        f[k+gap]=(y+(x<<bits))&keep
            f=[(x<<(a*bits))&keep for x,a in zip(f,row)]
        z=sum(x<<(k*bits) for x,k in zip(f,ends))&keep
        coeff=[(z>>(k*bits))&pad for k in range(p+1)]
        assert coeff[0]==1
        energy=[]
        for k in range(p+1):
            energy.append(2*k*coeff[k]-sum(coeff[j]*energy[k-j] for j in range(1,k+1)))
        return energy
    cutoff=(p+6)//4
    total=[0]*(p+1)
    for a in range(1,cutoff-1):
        for b in range(1,cutoff-a):
            for c in range(1,cutoff-a-b+1):
                for shifts in product(range(3),repeat=3):
                    dims=tuple(sorted((d-h for d,h in zip((a,b,c),shifts)),reverse=True))
                    if dims[-1]<1: continue
                    mult=prod((1,-2,1)[h] for h in shifts)
                    for k,e in enumerate(positive_box(dims)):
                        total[k]+=mult*e
    assert all(x%3==0 for x in total)
    return {i:x//3 for i,x in enumerate(total) if x}
if __name__=="__main__":
    import sys
    print(calculate(int(sys.argv[1]) if len(sys.argv)>1 else 40))
