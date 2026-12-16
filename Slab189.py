"""Arbitrarily many coupled exceptional cuts, separated by exact
two-contact maps. Euler trails encode all possible local supports.
All edge occurrence counts are even ACROSS A CUT; individual edges
can have any multiplicity. Auxiliary columns are removed after reading.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import permutations,product
from Tiles189 import sites,adj,key
from Excess189 import vec,collect,inward,chain
from Block189 import transfer

# A tagged ordering is required by transfer(): source pair first, outer
# contacts last. Isomorphic supports can share a transfer calculation.
def canonical(E,left,right):
    nodes=set(v for e in E for v in e)
    tags={v:(int(v in left),int(v in right)) for v in nodes}
    neighbors={v:Counter() for v in nodes}
    for a,b in E:
        neighbors[a][b]+=1
        neighbors[b][a]+=1
    colors=tags
    while True:
        code={v:(colors[v],tuple(sorted((colors[w],k) for w,k in neighbors[v].items())))
                 for v in nodes}
        index={v:i for i,v in enumerate(sorted(set(code.values())))}
        new={v:index[code[v]] for v in nodes}
        if len(index)==len(set(colors.values())):
            colors=new
            break
        colors=new
    def rank(v):
        return (0 if v in left else 2 if v in right else 1,colors[v])
    cells=defaultdict(list)
    for v in nodes:cells[rank(v)].append(v)
    options=[list(permutations(cells[i])) for i in sorted(cells)]
    best=None
    for blocks in product(*options):
        ids={v:i for i,v in enumerate(u for block in blocks for u in block)}
        val=tuple(sorted(key(ids[a],ids[b]) for a,b in E))
        if best is None or val<best:best=val
    lo=len(set(right))
    return len(nodes)-lo,lo,int(left[0]!=left[1]),int(lo==2) if lo else -1,best

@lru_cache(maxsize=150)
def slabs(inner,pattern,terminal):
    assert pattern and all(j>=2 for j in pattern)
    pending=[2*j for j in pattern]+([2] if not terminal else [])
    top=len(pattern)
    shell=tuple(sites(inner+top))
    route=[]
    aux=[]
    seen=set()
    counts=defaultdict(Counter)
    def visit(q,i,t):
        if not t:
            assert i==0 and len(aux)==(0 if terminal else 2)
            if q<start:return
            left=(start,q)
            right=tuple(sorted(aux))
            E=tuple(sorted(route))
            witness=(left,right,E)
            if witness not in seen:
                seen.add(witness)
                counts[canonical(E,left,right)][left,right]+=1
            return
        if i>top:
            assert pending[top]==1
            pending[top]=0
            for v in shell:
                aux.append(v)
                visit(v,top,t-1)
                aux.pop()
            pending[top]=1
            return
        for j in (i-1,i+1):
            r=min(i,j)
            if r<0 or r>=len(pending) or not pending[r]:continue
            # Leaving a side forever may strand unused edges.
            if pending[r]==1 and ((j<i and any(pending[r+1:])) or j>i):continue
            pending[r]-=1
            if j>top:
                aux.append(q)
                visit(None,j,t-1)
                aux.pop()
            else:
                for v in adj(q,inner+j):
                    route.append(key(q,v))
                    visit(v,j,t-1)
                    route.pop()
            pending[r]+=1
    for start in sites(inner):
        visit(start,0,sum(pending))
    return dict(counts)

def inject(inner,pattern,H,F):
    terminal=F is None
    collection={():chain(H)} if terminal else {}
    result=defaultdict(lambda:vec(H))
    for tile,where in slabs(inner,pattern,terminal).items():
        G=transfer(tile,H,H//2)
        for (left,right),w in where.items():
            if right not in collection:collection[right]=collect(*right,F,H)
            a=collection[right]
            dest=result[left]
            for m,row in enumerate(dest):
                for (i,t),v in G[m].items():
                    if i>=len(row):continue
                    assert t<=m+2*i
                    for j in range(len(row)-i):row[i+j]+=w*v*a[t][j]
    return dict(result)

@lru_cache(maxsize=512)
def build(inner,pattern,H):
    if not pattern:
        c=chain(H)
        return {(a,a):c for a in sites(inner)}
    if pattern[0]==1:
        return inward(build(inner+1,pattern[1:],H),inner+1,H)
    end=pattern.index(1) if 1 in pattern else len(pattern)
    after=build(inner+end+1,pattern[end+1:],H) if end<len(pattern) else None
    return inject(inner,pattern[:end],H,after)

def read(pattern,H,m=1):
    return build(0,tuple(pattern),H).get(((0,0),(0,0)),vec(H))[m]
def words(radius,total):
    if not radius:
        if total==0:yield ()
        return
    for x in range(1,total-radius+2):
        for y in words(radius-1,total-x):
            yield (x,)+y
def size(inner,pattern,terminal):
    x=slabs(inner,pattern,terminal)
    return len(x),sum(sum(row.values()) for row in x.values())
if __name__=='__main__':
    for n in (0,1,2):
        for b in ((2,),(3,),(2,2)):
            for end in (True,False):
                print(n,b,end,size(n,b,end),flush=True)
