"""All weight-eight monochromatic images in a 3D dyadic box.
A primitive set meets at least two binary coordinate classes.
Lift six coarse edges (midpoints) and complete by at most one pair.
For L>=32 comparison with 16 is also made per primitive shape.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import product,permutations
from Uniform193 import neigh,sphere
from Spokes193 import lattice,xormul
from Dyadic193 import sites
from Grid193 import save

O=(0,0,0)
def shift(L,v,c):return tuple((x+y)%L for x,y in zip(v,c))
def shape(L,S):
    return min(tuple(sorted(tuple((x-y)%L for x,y in zip(v,o)) for v in S)) for o in S)
def orbit(L,S):
    return min(shape(L,[tuple((v[j]*s)%L for j,s in zip(axes,signs)) for v in S])
               for axes in permutations(range(3)) for signs in product((1,-1),repeat=3))
def parity(S):
    return tuple(sorted(Counter(tuple(v%2 for v in pt) for pt in S).values()))
def stabilizer(L,S):
    return sum({shift(L,x,t) for x in S}==set(S) for t in S) # canonical set contains 0
def dist(L,v,w):
    return sum(min((x-y)%L,(y-x)%L) for x,y in zip(v,w))
def diameter(L,S):
    return max(min((x-y)%L,(y-x)%L) for v in S for w in S for x,y in zip(v,w))
def mask(L,v):return 1<<(v[0]+L*(v[1]+L*v[2]))
def rawsy(L):
    power,_,_=lattice(L)
    @lru_cache(None)
    def f(v):return power(mask(L,v),L//2-1)
    return f
def basal():
    col,_,mat=sites(3,4)
    tab={}
    for w in mat[1]:
        while w:
            j=w.bit_length()-1
            if j not in tab:tab[j]=w;break
            w^=tab[j]
    basis=list(tab.values())
    assert len(basis)==16
    w=0; S=set();n=0
    for i in range(1<<16):
        if i:w^=basis[(i&-i).bit_length()-1]
        if w.bit_count()==8:
            n+=1;S.add(shape(4,[v for j,v in enumerate(col[0]) if w>>j&1]))
    assert n==300
    assert sum(Fraction(32,stabilizer(4,s)) for s in S)==n
    return S

def footprint(p):
    L=2*p
    syn=rawsy(p)
    def midpoint(v,w):
        return tuple((2*x+(0 if y==x else 1 if (y-x)%p==1 else -1))%L
                     for x,y in zip(v,w))
    out=set()
    def record(e):
        mid=[midpoint(v,w) for v,w in e]
        counts=parity(mid)
        if counts not in ((2,2,2),(2,4)):return
        # mod out translations by coarse lattice vectors only
        out.add(min(tuple(sorted(tuple((x-2*(y//2))%L for x,y in zip(v,o)) for v in mid))
            for o in mid))
    def dfs(path):
        if len(path)==6:
            if O in neigh(p,path[-1]):record(zip(path,path[1:]+[O]))
            return
        for u in neigh(p,path[-1]):
            if u not in path:dfs(path+[u])
    dfs([O])
    # At p>=8 a coarse six-edge set with more than one direction and a
    # nonzero boundary has at least one unit shell by the sixth-order proof.
    side=sphere(p,O,1)
    choices=[neigh(p,v) for v in side]
    for dst in product(*choices):
        if not xormul(syn(v) for v in dst):record(zip(side,dst))
    return sorted(out)

def primitive(L):
    assert L>=8
    p=L//2
    syn=rawsy(L)
    sets=set()
    if p==4:
        # 4+4. Both halves are complete parallel coarse coordinate lines.
        for j in range(3):
            a=[tuple(2*k if i==j else 0 for i in range(3)) for k in range(4)]
            for t in product(range(1,L,2),repeat=2):
                b=[v[:j]+(2*k,)+v[j:] for v in [t] for k in range(4)]
                if not xormul(syn(v) for v in a+b):sets.add(shape(L,a+b))
    rest={syn(v):v for v in product(range(1,L,2),repeat=3)}
    assert len(rest)==p**3
    stencils=footprint(p)
    accepted=Counter()
    for S in stencils:
        target=xormul(syn(v) for v in S)
        if not target:continue # a nonempty pair cannot have zero syndrome
        matches=[(v,rest[h^target]) for h,v in rest.items() if (h^target) in rest]
        assert len(matches) in (0,2)
        if not matches:continue
        t=shape(L,(*S,*matches[0]))
        assert len(t)==8 and not xormul(syn(v) for v in t)
        sets.add(t)
        accepted[parity(t)]+=1
    print('primitive',L,'tested',Counter(parity(s) for s in stencils),'pass',accepted,
          'classes',Counter(parity(s) for s in sets),flush=True)
    return sets

def group_summary(L,S):
    orbits=defaultdict(list)
    for s in S:orbits[orbit(L,s)].append(s)
    results=[]
    for o,ss in sorted(orbits.items()):
        a=stabilizer(L,o)
        results.append(dict(label=parity(o),shape=o,translations=len(ss),stabilizer=a,
                            per_site=str(Fraction(len(ss),a)),diameter=diameter(L,o)))
    return results

def differences(L):
    return {shape(L,set(sphere(L,O,1)) ^ set(sphere(L,v,1)))
            for v in product((0,1,L-1),repeat=3) if sum(i!=0 for i in v)==2}

def allsets(L):
    if L==4:return basal()
    return primitive(L)|{tuple(tuple(2*x for x in v) for v in s) for s in allsets(L//2)}

def build():
    if not __debug__:raise RuntimeError('assertions required')
    rec=[]; previous=None; sixteen=None
    for L in (4,8,16,32):
        prim=basal() if L==4 else primitive(L)
        if L==16:sixteen=prim
        if L==32:assert {shape(16,s) for s in prim}==sixteen
        full=prim|({tuple(tuple(2*x for x in v) for v in s) for s in previous} if previous else set())
        previous=full
        syn=rawsy(L)
        assert all(not xormul(syn(v) for v in t) for t in full)
        summary=group_summary(L,prim)
        count=sum(Fraction(L**3,stabilizer(L,s)) for s in full)
        print('L',L,'all shapes',len(full),'total',count,'per site',count/L**3,
              'primitive octahedral pairs',len(differences(L)&prim),flush=True)
        for row in summary:print(row,flush=True)
        rec.append(dict(L=L,primitive_shapes=summary,total=int(count),per_site=str(count/L**3)))
    return rec
if __name__=='__main__':save('Octets193',build())
