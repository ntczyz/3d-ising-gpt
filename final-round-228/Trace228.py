"""Independent exact checks of (3.8)-(3.12), (3.19), (4.44)-(4.45).
Univariate t, polynomial y and a formal primitive root. No float arithmetic.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from pathlib import Path

@lru_cache(None)
def phi(n):
    p=[-1]+[0]*(n-1)+[1]
    for k in range(1,n):
        if n%k:continue
        q=phi(k)
        a=[0]*(1+len(p)-len(q))
        for i in reversed(range(len(a))):
            c=p[i+len(q)-1]
            a[i]=c
            for j,v in enumerate(q):p[i+j]-=c*v
        assert not any(p)
        p=a
    assert p[-1]==1
    return p

def reduce(v):
    """Remainder at a primitive nth root, n=len(v)."""
    v=list(v);q=phi(len(v))
    for r in reversed(range(len(q)-1,len(v))):
        if not v[r]:continue
        c=v[r]
        for i,a in enumerate(q):v[r+1-len(q)+i]-=a*c
    assert not any(v[len(q)-1:])
    return v[:len(q)-1]

def character(m,k):
    a=[0]*m
    for j in range(m):a[(k*j)%m]+=1
    b=reduce(a)
    assert not any(b[1:]) and b[0] in (0,m)
    return b[0]//m

def trace(V,E,m=7):
    degree=[sum(i in edge for edge in E) for i in range(V)]
    allowed={(d,s):[v for v in (0,1) if character(m,s-d*v)]
             for d in set(degree) for s in range(d+1)}
    p=Counter()
    # Expand each edge into 1,z_v,z_w,z_v*z_w/y, before any vertex choices.
    for state in product(range(4),repeat=len(E)):
        incident=[0]*V
        for (a,b),x in zip(E,state):
            incident[a]+=x&1
            incident[b]+=x>>1
        for flags in product(*(allowed[k] for k in zip(degree,incident))):
            k=sum(flags)
            # Set the auxiliary z's to 1 after the character projection.
            p[k,3*k-state.count(3)]+=1
    return p

def spins(V,E):
    p=Counter()
    for s in product((0,1),repeat=V):
        k=sum(s)
        p[k,3*k-sum(s[i]*s[j] for i,j in E)]+=1
    return p

def norm(p,m):
    """Product over rotations mod t^(2*m+1) using x^m=1, then Phi_m(x)=0."""
    v={(0,0,0):1}
    for j in range(m):
        u=Counter()
        for (k,h,a),b in v.items():
            for (e,f),z in p.items():
                if k+e<=2*m:u[k+e,h+f,(a+j*e)%m]+=b*z
        v=u
    out=Counter()
    for k,h in sorted({(k,h) for k,h,a in v}):
        r=reduce([v[k,h,a] for a in range(m)])
        assert not any(r[1:])
        if r[0]:out[k,h]=r[0]
    return out

def logderiv(p,R):
    a=Counter()
    assert p[0,0]==1
    for n in range(1,R+1):
        for (e,f),z in p.items():
            if e==n:a[n,f]+=e*z
            if 0<e<n:
                for k in range(3*(n-e)+1):
                    if (n-e,k) in a:a[n,k+f]-=z*a[n-e,k]
    return a

for title,V,E in [('isolated',1,[]),('square',4,[(0,1),(1,2),(2,3),(3,0)]),
                  ('star6',7,[(0,i) for i in range(1,7)]),
                  ('two plaquettes',6,[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)])]:
    q=trace(V,E)
    assert q==spins(V,E)
    h=logderiv(q,24)
    for m in range(1,13):
        a=norm(q,m)
        assert a[0,0]==1 and all(not k%m and 0<=j<=3*k for k,j in a)
        assert all(a[m,j]==h[m,j] for j in range(3*m+1))
        assert all(2*a[2*m,j]==h[2*m,j]+sum(h[m,i]*h[m,j-i] for i in range(j+1))
                   for j in range(6*m+1))
    print(title,'7-phase trace and 12 norms through the second nonconstant order pass')
    if title=='star6':
        wrong=trace(V,E,6)
        assert wrong!=q and wrong[0,0]==2 and q[0,0]==1
        print('star6 with 6 phases instead: constant term',wrong[0,0],'vs',q[0,0])
data=json.loads((Path(__file__).with_name('BoxResult228.json')).read_bytes())
tests=0
for n,row in enumerate(data['Pal'][1:],1):
    m=2*n+1
    for k,val in enumerate(row):
        a=[0]*m
        for j in range(m):
            for i,c in enumerate(row):a[((i-k)*j)%m]+=c
        b=reduce(a)
        assert not any(b[1:]) and b[0]==m*val
        tests+=1
    assert sum(character(m-1,i)*c for i,c in enumerate(row))==row[0]+row[-1]!=row[0]
print('coefficient traces:',tests,'exact reconstructions. Width 2n aliases both endpoints in all 12 rows.')
print('PASS')
