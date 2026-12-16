"""One auxiliary mode with vertical eigenvalue s theta.
Compute the response of the 8-site root star to two contact occurrences.
No outside-grid Ising series or fitted amplitudes enter.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from Project189 import mask, STAR, star, cuts, grades, flip, dot, addto, nonzero
AUX = 1<<8
LEAVES=(2,3)
def aux(m):
    return int(bool(m&AUX))

def mul(A,B):
    C=defaultdict(lambda:defaultdict(int))
    for (i,j,d),x in A.items():
        for (a,b,e),y in B.items():
            if i+a>2 or j+b>2:continue
            flip(C[i+a,j+b,d+e],x,y)
    return {k:nonzero(v) for k,v in C.items() if nonzero(v)}

def normInv(pol):
    # (1+delta)^(-1) for a scalar. The displayed scalar has no mask.
    delta={k:{0:-x} for k,x in pol.items() if k!=(0,0,0) and x}
    assert pol[0,0,0]==1 and all(i+j for i,j,d in delta)
    run={(0,0,0):{0:1}}
    out=Counter({(0,0,0):1})
    while run:
        run=mul(run,delta)
        for k,row in run.items():out[k]+=row[0]
    return {k:{0:x} for k,x in out.items() if x}

def sources(legs):
    # A 9-site cross section. All eight core columns have s. The ninth has s theta.
    edges=[(1<<i)^AUX for i in legs]
    D={(i,j,0):Counter(mask(f)^mask(g) for f in combinations(STAR,i)
        for g in combinations(edges,j)) for i in range(3) for j in range(len(edges)+1)}
    eta={(0,0,0):{0:1}}
    # For nonempty masks in eta only s^2 is needed. f(0) uses
    # D at s=0 and the contact-only transverse graph is a tree.
    for j in range(len(edges)+1):
        for m,x in D[0,j,0].items():
            if m.bit_count()==2:eta.setdefault((2,j,aux(m)),{})[m]=x
    alpha={k:v[0] for k,v in mul(D,eta).items() if v.get(0)}
    E=mul(D,normInv(alpha))
    f=mul(E,eta)
    G={k:v[0] for k,v in mul(eta,f).items() if v.get(0)}
    V=defaultdict(lambda:Counter())
    for (i,j,d),row in f.items():
        for m,x in row.items():
            for delta,cost,y in star(m&255,2-i):
                if i+cost+max(0,(m^delta).bit_count()-4)>2:continue
                V[i+cost,j,d][m^delta]+=x*y
    V={k:nonzero(row) for k,row in V.items() if nonzero(row)}
    return E,V,normInv(G)

def response(legs):
    # Tags (a,b,c,d) mean z^a/(z-1)^b/(z-theta)^c * theta^d.
    # Solve the unscaled diagonal recursion through degree (2,2).
    E,V,Ginv=sources(legs)
    assert E.pop((0,0,0))=={0:1}
    U=defaultdict(lambda:defaultdict(int))
    for i,j in grades(4):
        if max(i,j)>2:continue
        rhs=defaultdict(lambda:defaultdict(int))
        for (t,w,d),xs in V.items():
            if (t,w)==(i,j):addto(rhs[0,0,0,d],xs)
        for (r,t,a,b,c,d),xs in U.items():
            for (s,w,e),h in E.items():
                if (r+s,t+w)==(i,j):flip(rhs[a,b,c,d+e],xs,h)
        for (a,b,c,d),xs in rhs.items():
            for m,x in xs.items():
                if not x:continue
                l=m.bit_count()-4
                u=aux(m)
                if l==0:U[i,j,a,b+1-u,c+u,d+u][m]+=x
                elif l<0:
                    for q in range((2-i)//(-l)+1):
                        U[i-q*l,j,a+q,b,c,d-u*q][m]-=x
                else:
                    for q in range(1,(2-i)//l+1):
                        U[i+q*l,j,a-q,b,c,d+q*u][m]+=x
    ans=Counter()
    for (i,j,a,b,c,d),x in U.items():
        if b+c==0:continue
        for (s,w,e),y in V.items():
            if s+i>2 or w+j>2:continue
            z=dot(x,y)
            if not z:continue
            for (f,r,g),v in Ginv.items():
                if i+s+f<=2 and j+w+r==2:
                    ans[i+s+f,a,b,c,d+e+g]+=z*v[0]
    return Counter(nonzero(ans))

@lru_cache(None)
def kernel_terms():
    diag=response((2,))
    pair=response((2,3))
    assert diag==response((3,))
    pair.subtract(diag)
    pair.subtract(diag)
    return dict(diag=nonzero(diag),pair=nonzero(pair))

def crossed(n,b,c):
    # [u^n] (1-u)^(-b)(1-theta*u)^(-c). Both poles are enclosed.
    if n<0:return
    for k in range(n+1) if b and c else [n if c else 0]:
        yield k,(comb(k+c-1,k) if c else 1)*(comb(n-k+b-1,n-k) if b else 1)

@lru_cache(None)
def kernel(n,kind,j):
    out=Counter()
    for (s,a,b,c,d),x in kernel_terms()[kind].items():
        if j!=s:continue
        assert n+3+a>=0
        for k,v in crossed(n+4+a-b-c,b,c):out[d+k]+=v*x
    return nonzero(out)
