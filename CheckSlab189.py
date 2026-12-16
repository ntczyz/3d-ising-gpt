"""Generate the radial expansion without prior Ising coefficients.
Only after generation use independent series of older rounds to check it.
"""
from collections import Counter
from fractions import Fraction
from pathlib import Path
from Slab189 import words,read,size
from Square189 import solve
from Physical189 import compute
from Build189 import save
import json

def reference(m):
    f=json.loads(Path('AxisFold135.json').read_text())
    a=f['numerator']
    b=f['denominator']
    assert m<=11
    v=[Fraction(0)]
    u=[1]
    for i in range(1,m+1):
        v.append(Fraction(a[i]-sum(v[i-j]*b[j] for j in range(1,i+1)),b[0]))
        if i>1:u.append(2*(i*v[-1]-(i-1)*v[-2])/3)
    return u

def run(M=6):
    direct=solve(M,M)
    data={}
    by=Counter({(1,0):1})
    for j in range(1,M+1):
        for R in range(1,j+1):
            for pattern in words(R,j):
                x=direct.get(pattern,0)
                row=[x] if j==M else read(pattern,2*(M-j)+1)
                assert row[0]==x
                data[pattern]=row
                for k,v in enumerate(row): by[2*(j+k)+1,j-R]+=v
    total=[sum(v for (d,e),v in by.items() if d==2*i+1) for i in range(M+1)]
    print(total,flush=True)
    checks=0
    for R,N in [(1,13),(2,13),(3,9),(4,9)]:
        adj=compute(R,N)
        for p,row in data.items():
            for k,v in enumerate(row):
                if 1+2*(sum(p)+k)<=N and len(p)<=R:
                    key=(2*k+1,)+tuple(2*t for t in p)+(0,)*(R-len(p))
                    assert adj.get(key,0)==v,(key,v)
                    checks+=1
    assert data[1,2,2][:2]==[1072,87028] and data[2,2,1][:2]==[-1072,-656]
    assert data[3,][1]+data[1,3][0]+data[2,2][0]==-92
    assert total==reference(M+1)
    save('Slab' if M==6 else 'SlabLong',dict(table={','.join(map(str,p)):v for p,v in data.items()},
        by_excess={i:[by[i,e] for e in range(max(1,(i-1)//2))] for i in range(1,2*M+2,2)},
        uniform=total,independent_3d_checks=checks,
        independent_s1_checks=len(data)-2**(M-1)))
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    import sys
    run(7 if '--long' in sys.argv else 6)
