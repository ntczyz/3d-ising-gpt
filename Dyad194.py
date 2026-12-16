"""Binary-digit tensor evaluation of arbitrary products of local spins
on the zero-field simple cubic torus at K0=-i*pi/4. Fixed number of marks,
unbounded bit length. Pure integer operations, no vector indexed by the box.
"""
from itertools import product
from functools import lru_cache,reduce
from operator import xor
from collections import namedtuple

O=(0,0,0)
B=list(product((0,1),repeat=3))
C=list(product((-1,0,1),repeat=3))
G=list(product((-1,0,1),(-1,0,1),(-2,-1,0)))
H=[(0,0,0),(1,0,1),(-1,0,1),(0,1,1),(0,-1,1),(0,0,2)]
J=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
K=len(C)
def xorall(a):return reduce(xor,a,0)
def bits(t):
    while t:
        h=t&-t
        yield h.bit_length()-1
        t^=h

def col(c,b):
    res=[0]*8
    for u in J:
        p=tuple(x+y+z for x,y,z in zip(c,b,u))
        d=B.index(tuple(k&1 for k in p))
        l=C.index(tuple(k//2 for k in p))
        res[d]^=1<<l
    return tuple(res)
S=[[col(c,b) for c in C] for b in B]
def last(c,b):
    return 1<<B.index(tuple((x+y)&1 for x,y in zip(c,b)))
Z=[[last(c,b) for c in C] for b in B]

def basis(rows):
    tab={}
    for v in rows:
        while v:
            h=v.bit_length()-1
            if h not in tab:
                tab[h]=v;break
            v^=tab[h]
    # Make the state independent of the order of generation.
    for k in sorted(tab):
        for j in tab:
            if j>k and tab[j]>>k&1:tab[j]^=tab[k]
    return tuple(tab[k] for k in sorted(tab))

def coarsen(row,d):
    out=[0]*8
    for h in bits(row):
        i,t=divmod(h,K)
        a=S[d[i]][t]
        for b,v in enumerate(a):
            if v:out[b]^=v<<(i*K)
    return out

def descend(rows,d):
    return basis(v for row in rows for v in coarsen(row,d) if v)

def visible(rows,d):
    for v in rows:
        if xorall(Z[d[h//K]][h%K] for h in bits(v)):return False
    return True

def green_step(c,d):
    out=0
    for h in H:
        q=tuple(x+y-z for x,y,z in zip(c,d,h))
        if all(t%2==0 for t in q):
            out^=1<<G.index(tuple(t//2 for t in q))
    return out

U=[[green_step(c,d) for c in G] for d in C]
SUB=[[C.index(tuple(a-b for a,b in zip(x,y))) for y in B] for x in B]
START=1<<G.index((0,0,-1))
END=sum(1<<k for k,c in enumerate(G) if c[2]==0)
@lru_cache(maxsize=100000)
def advance(v,d):
    return xorall(U[d][j] for j in bits(v))

# level 0 at the beginning, 1 for the second bit and 2 thereafter.
# pairs are black targets and white origins, and an auxiliary Green mask.
State=namedtuple('State','rows pairs active stripe level')
def initial(m):
    return State((sum(1<<(i*K+C.index(O)) for i in range(m)),),(),0,0,0)

def step(state,d,top=False):
    rows,pairs,active,stripe,level=state
    if top and not visible(rows,d):return 0
    m=len(d)
    if level==0:
        colors=[sum(B[h])&1 for h in d]
        pairs=tuple((i,j,START) for i in range(m) for j in range(m)
                    if colors[i]==0 and colors[j]==1)
    if level==1:stripe^=sum(B[h][0] for h in d)&1
    for i,h in enumerate(d):
        if B[h][2]:active|=1<<i
    pairs=tuple((i,j,advance(v,SUB[d[i]][d[j]])) for i,j,v in pairs if v)
    if top:
        power=stripe^xorall((v&END).bit_count()&1 for i,j,v in pairs if active>>j&1)
        return (-1)**power
    return State(descend(rows,d),pairs,active,stripe,min(2,level+1))

def words(r,V):
    for j in range(r):
        yield tuple(((x>>j&1)<<2)|((y>>j&1)<<1)|(z>>j&1) for x,y,z in V)

def spin(r,V,report=False):
    assert r>=2
    state=initial(len(V));limit=1;cnt=0
    for j,d in enumerate(words(r,V)):
        if j==r-1:
            ans=step(state,d,True)
            return (ans,limit,cnt) if report else ans
        state=step(state,d)
        limit=max(limit,len(state.rows))
        cnt=max(cnt,len(state.pairs))

# Inputs per digit: an ordered list of bond starts. Repetitions are allowed
# because this evaluates moments of the energy, not elementary sums.
def bonds(d,c):
    e=[];n=[]
    for b,k in zip(d,c,strict=True):
        e.extend((b,b^k))
        n.append(b&k)
    return tuple(e),tuple(n)

def moment_entry(r,V,axes):
    q=initial(2*len(V));c=tuple(4>>a for a in axes)
    for j,d in enumerate(words(r,V)):
        e,c=bonds(d,c)
        q=step(q,e,j==r-1)
    return q

def at_green(r,x,y):
    v=START
    for a,b in words(r,[x,y]):v=advance(v,SUB[a][b])
    return (v&END).bit_count()&1
