"""Two independent contractions of layers, exact at q_horizontal=1/2."""
from fractions import Fraction
from math import comb

def check(rows,cols,layers):
    n=rows*cols
    states=range(1<<n)
    edges=[(i,i+1) for i in range(n) if i%cols+1<cols]+[(i,i+cols) for i in range(n-cols)]
    weights=[2**(len(edges)-sum(((s>>a)^(s>>b))&1 for a,b in edges)) for s in states]
    z=sum(weights)
    c=[Fraction(sum((-1)**((s&a).bit_count())*weights[s] for s in states),z) for a in states]
    pairs=[a for a in states if a.bit_count()==2]
    S=sum(c[a]**2 for a in pairs)
    B=sum(c[a]**2 for a in states if a.bit_count()==4)
    V=sum(c[a]*c[b]*c[a^b] for a in pairs for b in pairs)
    # Expand true spin-to-spin interlayer products to degree four.
    coef=[[sum((-1)**j*comb(h,j)*comb(n-h,k-j)
               for j in range(k+1) if j<=h and k-j<=n-h)
           for k in range(5)] for h in range(n+1)]
    v=[[w,0,0,0,0] for w in weights]
    for _ in range(layers-1):
        out=[]
        for s in states:
            vnew=[0]*5
            for t in states:
                poly=coef[(s^t).bit_count()]
                for k in range(5):
                    vnew[k]+=sum(poly[i]*v[t][k-i] for i in range(k+1))
            out.append([weights[s]*a for a in vnew])
        v=out
    jet=[Fraction(sum(p[k] for p in v),z**layers) for k in range(5)]
    m=layers-1
    assert jet[:4]==[1,0,m*S,0]
    assert jet[4]-jet[2]**2/2 == m*(B-S**2/2)+(m-1)*(V-S**2)
    return S,B+V-3*S**2/2

if __name__=='__main__':
    for dims in ((2,2,3),(2,3,4)):
        print(dims,check(*dims))
