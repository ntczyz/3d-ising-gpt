"""Exact local projection for neighboring diamond chains on the cubic lattice.

Use the period (2,2,2) along the chains. The projected two-chain test
keeps bonds internal to each chain and bonds from a chain to one of
the five shared visible sites. Other bonds are cut explicitly.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod

AXES=((1,0,0),(0,1,0),(0,0,1))
ZERO=(0,0,0)
def add(p,q): return tuple(x+y for x,y in zip(p,q))
def sub(p,q): return tuple(x-y for x,y in zip(p,q))
def prefix(n): return ((n+2)//3,(n+1)//3,n//3)
def periodic(p):
    k=sum(p)//6
    return tuple(x-2*k for x in p)
def neighbours(p):
    for d in AXES:
        yield periodic(add(p,d))
        yield periodic(sub(p,d))
def hidden_keys(p):
    """Return owner singleton or the empty list for a visible site."""
    n=sum(p); rail=sub(p,prefix(n))
    c=(rail[0]+2*rail[1])%3
    if c==0: return [rail]
    if c==1 and n%2==0: return [sub(sub(p,AXES[n%3]),prefix(n-1))]
    return []
def chain(r):
    points=[add(r,prefix(n)) for n in range(6)]
    points += [add(add(r,prefix(n-1)),AXES[n%3]) for n in range(0,6,2)]
    return set(points)
def footprint(r):
    return {q for p in chain(r) for q in neighbours(p) if not hidden_keys(q)}
def touching(p):
    return {r for q in neighbours(p) for r in hidden_keys(q)}

def bonds(r, shared):
    hidden=sorted(chain(r)); ids={p:i for i,p in enumerate(hidden)}
    sids={p:i for i,p in enumerate(shared)}
    inside=[(i,ids[q]) for i,p in enumerate(hidden) for q in neighbours(p)
            if q in ids and i<ids[q]]
    ext=[(i,sids[q]) for i,p in enumerate(hidden) for q in neighbours(p) if q in sids]
    return hidden,inside,ext

def factor(r, shared, same=14, different=9):
    hidden,inside,ext=bonds(r,shared)
    degree=len(inside)+len(ext)
    weights=[same**i*different**(degree-i) for i in range(degree+1)]
    f=[0]*32
    for s in range(1<<len(hidden)):
        t=[(s>>i)&1 for i in range(len(hidden))]
        m=sum(t[i]==t[j] for i,j in inside)
        for w in range(32):
            k=m+sum(t[i]==((w>>j)&1) for i,j in ext)
            f[w]+=weights[k]
    return f, (len(hidden),len(inside),len(ext))

def walsh(f):
    return [sum(z*(-1)**((s&a).bit_count()) for s,z in enumerate(f))
            for a in range(32)]

def source_polynomials(r,shared):
    """Walsh coefficients after removing the common spin/cosh normalization."""
    points,ins,ext=bonds(r,shared)
    h=len(points)
    edges=[(1<<i)^(1<<j) for i,j in ins]+[(1<<i)^(1<<(h+j)) for i,j in ext]
    terms=[[0]*(len(edges)+1) for _ in range(32)]
    odd=subset=0
    for k in range(1<<len(edges)):
        if k:
            changed=(k&-k).bit_length()-1
            odd^=edges[changed]
            subset^=1<<changed
        if odd%2**h==0:
            terms[odd>>h][subset.bit_count()]+=1
    return terms

def leading_channel(f,g,order):
    hits=Counter()
    for mask in range(32):
        if mask.bit_count()!=order: continue
        for i,x in enumerate(f[mask]):
            for j,y in enumerate(g[mask]):
                if x and y: hits[i+j]+=x*y
    n=min(hits)
    return n,hits[n]

if __name__=='__main__':
    d=(2,-1,-1)
    A=footprint(ZERO); B=footprint(d)
    shared=sorted(A&B,key=lambda p:(sum(p),p))
    owners={p:touching(p) for p in A}
    pairs=Counter(r for rs in owners.values() for r in rs if r!=ZERO)
    print('shared coordinates and owners',[(p,sorted(owners[p])) for p in shared])
    print('neighbour multiplicities',pairs)
    print('footprint degrees',Counter(map(len,owners.values())))
    assert len(A)==21 and sorted(pairs.values())==[5]*6
    assert Counter(map(len,owners.values()))=={2:12,3:9}
    f,fa=factor(ZERO,shared);g,gb=factor(d,shared)
    print('hidden, internal and shared bonds per chain',fa,gb)
    F,G=walsh(f),walsh(g)
    by_degree=defaultdict(int)
    for a in range(32):
        by_degree[a.bit_count()]+=F[a]*G[a]
    assert sum(by_degree.values())==32*sum(x*y for x,y in zip(f,g))
    assert by_degree[1]==by_degree[3]==by_degree[5]==0
    corrections={k:Fraction(by_degree[k],by_degree[0]) for k in (2,4)}
    print('mean-product relative extras at order 2,4',*(float(x) for x in corrections.values()))
    print('quartic nonzero, exact numerator, denominator',corrections[4].as_integer_ratio())
    hamming=0
    for k in range(6):
        group=[w for w in range(32) if w.bit_count()==k]
        hamming+=Fraction(sum(f[w] for w in group)*sum(g[w] for w in group),len(group))
    exact=sum(x*y for x,y in zip(f,g))
    print('exact/Hamming projection - 1',float(exact/hamming-1))

    fpoly=source_polynomials(ZERO,shared);gpoly=source_polynomials(d,shared)
    for order in (2,4):
        print('Walsh degree, leading t degree and coefficient',order,leading_channel(fpoly,gpoly,order))
    vis_edges=[(i,j) for i,p in enumerate(shared) for j,q in enumerate(shared[:i]) if q in neighbours(p)]
    assert vis_edges==[(1,0),(2,1)]
    b=[prod(14 if ((w>>i)^(w>>j))%2==0 else 9 for i,j in vis_edges) for w in range(32)]
    total=sum(b)
    induced_ratio=Fraction(total*sum(w*u*v for w,u,v in zip(b,f,g)),
                           sum(w*u for w,u in zip(b,f))*sum(w*v for w,v in zip(b,g)))
    print('induced cluster relative excess under visible-bond measure',float(induced_ratio-1))
