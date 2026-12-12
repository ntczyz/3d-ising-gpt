"""Independent exact test of the entire inverse conjugation, including signs.
No eigenvector or pressure is used. All arithmetic is integral after rescaling."""
from collections import defaultdict
from math import prod
from pathlib import Path
from fractions import Fraction
import json

def signs(s,b):
    return 1-2*((s&b).bit_count()&1)

def tensor(x,a,b,n):
    # full vertical spin kernel with diagonal a+b and off-diagonal a-b
    y=x[:]
    for i in range(n):
        bit=1<<i
        for j in range(1<<n):
            if not j&bit:
                l,r=y[j],y[j|bit]
                y[j],y[j|bit]=a*(l+r)+b*(l-r),a*(l+r)+b*(r-l)
    return y

def check(width,height,p,q,steps):
    n=width*height
    grid=[(x,y) for x in range(width) for y in range(height)]
    root=1|(1<<height)
    edges=[(1<<a)|(1<<b) for b,(x,y) in enumerate(grid)
           for a,(i,j) in enumerate(grid[:b]) if abs(x-i)+abs(y-j)==1]
    board=sum(1<<i for i,(x,y) in enumerate(grid) if (x+y)%2)
    rows=range(1<<n)
    D=[prod(q+p*signs(i,e) for e in edges) for i in rows]
    Di=[prod(q-p*signs(i,e) for e in edges) for i in rows]
    assert all(D[i]*Di[i]==(q*q-p*p)**len(edges) for i in rows)
    def forward(v):
        return tensor([d*x for d,x in zip(D,v)],q,p,n)
    def backward(v):
        return [d*x for d,x in zip(Di,tensor(v,p,q,n))]
    # Constant and nonconstant test vectors. Propagate the operator on a
    # signed Pauli basis, maintaining the exact common denominator.
    tests=[[1 for _ in rows],[1+(i*i+9*i+3)%67 for i in rows]]
    a,b,c,d=q*q+p*p,q*q-p*p,q*q+p*p,2*p*q
    unit=d**n*b**len(edges)
    tab={(root,0):1}
    values=[]
    for m in range(1,steps+1):
        for i in range(n):
            bit=1<<i
            tmp=defaultdict(int)
            for (s,f),weight in tab.items():
                if s&bit:
                    tmp[s,f]+=weight*a
                    tmp[s,f^bit]+=weight*b
                else:
                    tmp[s,f]+=weight*d
            tab=tmp
        for e in edges:
            tmp=defaultdict(int)
            for (s,f),weight in tab.items():
                if signs(e,f)<0:
                    tmp[s,f]+=weight*c
                    tmp[s^e,f]-=weight*d
                else:
                    tmp[s,f]+=weight*b
            tab=tmp
        assert all(weight*signs(s,board)<0 for (s,f),weight in tab.items())
        for x in tests:
            y=x
            for _ in range(m):
                y=forward(y)
            y=[signs(root,i)*v for i,v in enumerate(y)]
            for _ in range(m):
                y=backward(y)
            for i in rows:
                w=sum(weight*signs(s,i)*x[i^f] for (s,f),weight in tab.items())
                assert y[i]==w*(1<<(n*m))
            assert y[board]<0
        values.append(dict(m=m,terms=len(tab),exact=Fraction(sum(map(abs,tab.values())),unit**m)))
    return dict(t=Fraction(p,q),grid=[width,height],edges=len(edges),vectors=len(tests),
                configurations=1<<n,values=values)

if __name__=="__main__":
    data=[check(3,2,p,q,5) for p,q in [(1,4),(1,2),(2,3)]]
    for row in data:
        print(row["t"],[r["terms"] for r in row["values"]])
    Path(__file__).with_suffix(".json").write_text(json.dumps(data,indent=2,default=str)+"\n")

