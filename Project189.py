"""Fourth spectral band of a finite free transverse section at any distance.
Generate its series straight from the edges. No prior Ising series are read.
s marks the vertical and the seven root-star bonds. w marks all other bonds.
Set s=w=tanh(K) at the end. All scalar operations are exact integers.

The auxiliary weight z^a/(z-1)^b has its residue at one read after
multiplication by z^(n+3). It is unrelated to the distance variable.
"""
from collections import defaultdict, Counter
from itertools import combinations
from functools import lru_cache
from math import comb

CORE=((0,0),(1,0),(-1,0),(0,1),(0,-1),(2,0),(1,1),(1,-1))
ROOT=3
STAR=(3,5,9,17,34,66,130)
def radius(v):
    x,y=v
    return min(abs(x),abs(x-1))+abs(y)
def disk(k):
    return {(x,y) for x in range(-k,k+2) for y in range(-k,k+1)
            if radius((x,y))<=k}
def vertices(points):
    assert set(CORE)<=set(points)
    return CORE+tuple(sorted(set(points)-set(CORE)))
def graph(points):
    pts=vertices(points)
    index={p:1<<i for i,p in enumerate(pts)}
    edges=[index[x,y]^index[q] for x,y in pts for q in ((x+1,y),(x,y+1)) if q in index]
    assert sorted(e for e in edges if e&ROOT)==sorted(STAR)
    return [e for e in edges if not e&ROOT]
def mask(es):
    x=0
    for e in es:x^=e
    return x
def choose(a,b):
    if b<0:return 0
    return comb(a,b) if a>=0 else (-1)**b*comb(b-a-1,b)
def nonzero(d):
    return {a:b for a,b in d.items() if b}
def addto(out,v,f=1):
    for a,b in v.items():out[a]+=b*f
def flip(out,v,w):
    if len(v)>len(w):v,w=w,v
    for i,x in v.items():
        for j,y in w.items():out[i^j]+=x*y
def dot(v,w):
    if len(v)>len(w):v,w=w,v
    return sum(x*w.get(i,0) for i,x in v.items())
def triple(u,v,w):
    # Sum over i xor j xor k = 0. Exploit full permutation symmetry.
    u,v,w=sorted([u,v,w],key=len)
    return sum(x*y*w.get(i^j,0) for i,x in u.items() for j,y in v.items())
def grades(N):
    return [(d-j,j) for d in range(N+1) for j in range(d+1)]
def cuts(i,j):
    return ((a,b,i-a,j-b) for a in range(i+1) for b in range(j+1))

def outer_terms(es,N):
    # Edge-by-edge convolution, no truncation in geometry. A terminal outside
    # the fixed eight sites must still be matched by a remaining occurrence.
    out=[{} for _ in range(N+1)]
    out[0]={0:1}
    for idx,e in enumerate(es):
        for j in range(min(N,idx+1),0,-1):
            curr=out[j]
            cap=2*(N-j)
            for m,c in out[j-1].items():
                z=m^e
                if (z>>8).bit_count()<=cap:
                    curr[z]=curr.get(z,0)+c
    return out

def horizontal(es,N):
    # Walsh convolution kernel D_(i,j), discarding only exterior odd masks
    # that cannot be completed with the remaining total degree.
    outer=outer_terms(es,N)
    r={}
    for i,j in grades(N):
        v=Counter(mask(e) for e in combinations(STAR,i))
        cap=2*(N-i-j)
        w={m:x for m,x in outer[j].items() if (m>>8).bit_count()<=cap}
        a=defaultdict(int)
        flip(a,v,w)
        r[i,j]=dict(a)
    return r

def mainstate(D,N):
    # f=D eta/alpha, eta_m=s^|m| f_m. f_empty=1.
    alpha={}
    f={}
    eta=defaultdict(lambda:defaultdict(int))
    G={}
    E={}
    for i,j in grades(N):
        v=defaultdict(int)
        if i+j==0:v[0]=1
        else:
            for a,b,c,d in cuts(i,j):
                if (c,d) in eta:flip(v,D[a,b],eta[c,d])
        alpha[i,j]=v.get(0,0)
        e=defaultdict(int,D[i,j])
        for a,b,c,d in cuts(i,j):
            if a+b and alpha[a,b]:
                addto(v,f[c,d],-alpha[a,b])
                addto(e,E[c,d],-alpha[a,b])
        E[i,j]=nonzero(e)
        v=f[i,j]=nonzero(v)
        assert v.get(0,0)==int(i+j==0)
        for m,x in v.items():
            l=i+m.bit_count()
            if l+j<=N:eta[l,j][m]=x
        G[i,j]=sum(dot(eta[a,b],f[c,d]) for a,b,c,d in cuts(i,j) if (a,b) in eta)
    assert G[0,0]==1 and E[0,0]=={0:1}
    return f,alpha,G,E

@lru_cache(maxsize=None)
def local_products(roots,N):
    # Collect all choices in D_*^{-1} L D_* before applying to any mask.
    # The denominator (1-s^2)^(-7) is supplied in source().
    parts=[(mask(es),k) for k in range(8) for es in combinations(STAR,k)]
    acc=Counter()
    for F,i in parts:
        for H,j in parts:
            q=i+j+2*((H^roots)&ROOT).bit_count()
            acc[F^H^ROOT,q]+=(-1)**i
    return tuple((u,h,x) for (u,h),x in acc.items() if x and h<=N+6)

@lru_cache(maxsize=None)
def star(local,N):
    # If the input includes remote bits their cardinalities cancel.
    rows=Counter()
    for delta,h,x in local_products(local&ROOT,N):
        cost=h+2+local.bit_count()-(local^delta).bit_count()
        assert cost>=0
        for p in range((N-cost)//2+1):
            rows[delta,cost+2*p]+=x*comb(p+6,6)
    return tuple((m,h,x) for (m,h),x in rows.items() if x)

def source(f,N):
    # v=(D/alpha) U. Terms in the Perron direction are immaterial.
    V=defaultdict(lambda:defaultdict(int))
    for (i,j),row in f.items():
        for m,x in row.items():
            if m.bit_count()>N-i-j+2:continue
            for delta,cost,y in star(m&255,N-i-j):
                h=(m^delta).bit_count()
                if i+j+cost+max(0,h-4)<=N:
                    V[i+cost,j][m^delta]+=x*y
    return {ij:nonzero(row) for ij,row in V.items()}

def solve(V,E,N,full=False):
    # u=(z*diag(s^(4-h))-E)^(-1) v. Store s^i w^j z^a/(z-1)^b.
    # For a variational evaluation only u_h up to k+(h-4)_+/2 is needed.
    K=N if full else N//2
    U=defaultdict(lambda:defaultdict(int))
    for i,j in grades(K):
        rhs=defaultdict(lambda:defaultdict(int))
        if V.get((i,j)):addto(rhs[0,0],V[i,j])
        for (r,t,a,b),xs in U.items():
            if r<=i and t<=j and r+t<i+j:
                flip(rhs[a,b],E[i-r,j-t],xs)
        # 'q' is the order in the regular diagonal geometric series.
        for (a,b),xs in rhs.items():
            for m,x in xs.items():
                if not x:continue
                l=m.bit_count()-4
                if l==0:
                    U[i,j,a,b+1][m]+=x
                elif l<0:
                    for q in range((K-i-j)//(-l)+1):
                        U[i-q*l,j,a+q,b][m]-=x
                else:
                    cap=K+(0 if full else l//2)
                    for q in range(1,(cap-i-j)//l+1):
                        U[i+q*l,j,a-q,b][m]+=x
    return {key:nonzero(row) for key,row in U.items() if nonzero(row)}

def raw(V,E,U,N,full=False):
    # Exact through N. If full=True return v^T u. Otherwise use
    # 2 v^T u - u^T(z*diag(s^(4-h))-E)u with the half-order solution.
    ans=Counter()
    for (i,j,a,b),x in U.items():
        if b:
            for (r,t),y in V.items():
                if i+j+r+t<=N:ans[i+r,j+t,a,b]+=(1 if full else 2)*dot(x,y)
        if full:continue
        for (r,t,c,d),y in U.items():
            l=i+r
            w=j+t
            if b+d==0:continue
            if l+w<=N:
                for (e,f),h in E.items():
                    if e+f+l+w<=N and h:
                        ans[l+e,w+f,a+c,b+d]+=triple(x,y,h)
            if len(x)<=len(y):
                small,big=x,y
            else:
                small,big=y,x
            for m,z in small.items():
                if m not in big:continue
                s=l+4-m.bit_count()
                assert s>=0
                if s+w<=N:ans[s,w,a+c+1,b+d]-=z*big[m]
    return nonzero(ans)

def divide(P,G,N):
    out=Counter(P)
    for i,j in grades(N):
        line=[(a,b,v) for (u,w,a,b),v in out.items() if (u,w)==(i,j) and v]
        for (r,t),g in G.items():
            if g and 0<r+t<=N-i-j:
                for a,b,v in line:
                    out[i+r,j+t,a,b]-=g*v
    return nonzero(out)

def expansion(points,order,full=False):
    N=2*order
    es=graph(points)
    D=horizontal(es,N)
    f,alpha,G,E=mainstate(D,N)
    V=source(f,N)
    U=solve(V,E,N,full)
    A=raw(V,E,U,N,full)
    return divide(A,G,N)

def evalpower(terms,n):
    # z^(n+3+a)/(z-1)^b -> choose(n+3+a,b-1)
    r=Counter()
    for (s,w,a,b),x in terms.items():
        r[s,w]+=x*choose(n+3+a,b-1)
    return nonzero(r)

def newton(terms):
    # Vandermonde, including negative upper indices.
    tab=defaultdict(Counter)
    for (i,j,a,b),x in terms.items():
        for d in range(b):
            tab[i,j][d]+=x*choose(3+a,b-1-d)
    rows={ij:[v[d] for d in range(sum(ij)+1)] for ij,v in tab.items()
          if any(v.values())}
    assert all(d<=sum(ij) or v==0 for ij,row in tab.items() for d,v in row.items())
    return rows

def readrow(row,n):
    return sum(x*comb(n,d) for d,x in enumerate(row))

def merge(rows,k):
    ans=[0]*(2*k+1)
    for (i,j),v in rows.items():
        if i+j==2*k:
            for d,t in enumerate(v):ans[d]+=t
    return ans
