"""One exceptional cut through four horizontal occurrences.
Every other cut up to the last radius has exactly two occurrences.
Time is the infinite 1D chain. Keep every term through vertical degree H.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement,product
from Tiles189 import tiles,placements,sites,outward,key,name
from Block189 import transfer

def vec(H):
    return [[0]*((H-m)//2+1) for m in range(H+1)]
def add(dst,Y,w=1):
    for row,other in zip(dst,Y):
        for k,n in enumerate(other):row[k]+=w*n

def chain(H):
    a=vec(H)
    for row in a:row[0]=1
    return a

def step(v,same):
    H=len(v)-1
    Y=vec(H)
    for m,row in enumerate(Y):
        if m==0 and same:continue
        for j in range(int(same),m+len(row)):
            for k in range(len(row)):
                for jump,delta,sign in ((max(j-m,0),abs(j-m),1),(j,j+m,-int(same) if same else int(j>0))):
                    if k<jump or not sign:continue
                    i=k-jump
                    row[k]+=sign*((delta+1)*v[j][i]+2*sum(v[j][:i]))
    return Y

def collect(a,b,F,H):
    z=vec(H)
    for u,v in product(outward(a),outward(b)):
        y=F.get(key(u,v))
        if y:add(z,y)
    return z

def inward(F,r,H):
    # Supply an unordered pair table on shell r-1.
    out={}
    for a,b in combinations_with_replacement(sites(r-1),2):
        y=collect(a,b,F,H)
        if any(any(z) for z in y):out[a,b]=step(y,a==b)
    return out

@lru_cache(maxsize=80)
def minimal_tail(R,r,H):
    if R==r:
        # keep only the diagonal
        c=chain(H)
        return {(a,a):c for a in sites(R)}
    return inward(minimal_tail(R,r+1,H),r+1,H)

def insertion(R,r,H,tile_only=None):
    assert 1<=r<=R
    # The tile runs across cut r. If it is not terminal, it also
    # includes cut r+1 through its one auxiliary column.
    terminal=(r==R)
    C={():chain(H)} if terminal else {}
    F={} if terminal else minimal_tail(R,r+1,H)
    result=defaultdict(lambda:vec(H))
    for tile in ([tile_only] if tile_only else tiles(terminal)):
        where=placements(r,tile)
        if not where:continue
        G=transfer(tile,H,H//2)
        for (left,right),w in where.items():
            if right not in C:C[right]=collect(*right,F,H)
            a=C[right]
            dest=result[left]
            for m,row in enumerate(dest):
                for (i,t),v in G[m].items():
                    if i>=len(row):continue
                    assert t<=m+2*i
                    for j in range(len(row)-i):row[i+j]+=w*v*a[t][j]
    return dict(result)

def profile(R,r,H,tile_only=None):
    T=insertion(R,r,H,tile_only)
    for j in range(r-1,0,-1):T=inward(T,j,H)
    return T.get(((0,0),(0,0)),vec(H))

def solve(R,H):
    return [profile(R,r,H)[1] for r in range(1,R+1)]

if __name__=='__main__':
    for R in range(1,7):
        print(R,solve(R,7),flush=True)
