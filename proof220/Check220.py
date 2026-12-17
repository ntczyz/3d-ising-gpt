"""Finite certificate for the geometry and the leading monomials in round 220.
Imports the already checked round 219 layout. Standard library only.
"""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'proof219'))
from Check219 import cubic

U=128
pairs=list(combinations(range(4),2))
def model():
    # Each terminal has two routers. A router has two private connections
    # besides the link to its port. One extra long path restores degree 4.
    edges=[(i,4+2*i+j,9) for i in range(4) for j in range(2)]
    def owner(i,j):
        return 4+2*i+int([a for a in range(5) if a!=i].index(j)>=2)
    edges.extend((owner(i,j),owner(j,i),64) for i,j in pairs)
    edges.extend((owner(i,4),12,34) for i in range(4))
    edges.extend((4+2*i,5+2*i,192) for i in range(4))
    return edges

def geometry(edges):
    paths=cubic([(i,j,U*d) for i,j,d in edges])
    # Injective coordinates throughout the checked bounding box and a margin.
    P=set()
    for path in paths:
        for x,y,z in path:
            assert -128<x<1800 and -128<y<100000 and 0<=z<500
            P.add(x+(y<<12)+(z<<30))
    dirs=(1,-1,4096,-4096,1<<30,-(1<<30))
    yellow=[(a,b) for i,a in enumerate(dirs) for b in dirs[i:] if a+b!=0]
    assert len(set(a+b for a,b in yellow))==len(yellow)
    C=Counter(p+d for p in P for d in dirs if p+d not in P)
    plus=set()
    hist=Counter()
    for p in sorted(P):
        D={a for a in dirs if p+a in P}
        assert len(D) in (2,4)
        F=[p+a for a in dirs if a not in D]
        J=set()
        for a,b in yellow:
            if p+(a+b) in P:
                assert a in D or b in D
                J.update({a,b}-D)
        assert 2*len(J)<=len(F)
        S=[w for w in F if C[w]>1]
        assert all(w-p in J for w in S)
        need=len(F)//2-len(S)
        exclusive=[w for w in F if C[w]==1]
        assert 0<=need<=len(exclusive)
        plus.update(S)
        plus.update(exclusive[:need])
        hist[len(D),len(S)]+=1
    assert all(sum(1 if p+a in plus else -1 for a in dirs if p+a not in P)==0
               for p in P)
    print('induced sites',len(P),'pins',len(C),'plus',len(plus),'minus',len(C)-len(plus),
          'all fields zero, (degree,shared):',sorted(hist.items()))

def flows(edges):
    # Eliminate a spanning tree from a source parity problem. Enumerate every
    # free edge choice, and therefore the entire numerator, not only the leader.
    V=max(max(a,b) for a,b,w in edges)+1
    prev={0:None}
    seq=[0]
    adj=defaultdict(list)
    for j,(a,b,d) in enumerate(edges):
        adj[a].append((b,j))
        adj[b].append((a,j))
    tree=set()
    for a in seq:
        for b,j in adj[a]:
            if b not in prev:
                seq.append(b); prev[b]=a,j;tree.add(j)
    assert len(tree)==V-1
    free=sorted(set(range(len(edges)))-tree)
    endpoints=[(1<<a)|(1<<b) for a,b,w in edges]
    Z={}
    for s in range(16):
        if s.bit_count()%2: continue
        z=Counter()
        for m in range(1<<len(free)):
            parity=s
            weight=0
            for k,j in enumerate(free):
                if m>>k&1:
                    parity^=endpoints[j];weight+=edges[j][2]
            for x in seq[:0:-1]:
                if parity>>x&1:
                    j=prev[x][1]
                    parity^=endpoints[j];weight+=edges[j][2]
            assert not parity
            z[weight]+=1
        Z[s]=z
    return Z

def verify(Z,pweights,sw):
    def leading(a):
        d=min(k for k,v in a.items() if v)
        return d,a[d]
    top=Counter()
    def add(x,y,sgn):
        for j,v in x.items():
            for k,w in y.items(): top[j+k]+=sgn*v*w
    add(Z[15],Z[0],1)
    assert leading(Z[0])==(0,1)
    for (a,b),w in zip(pairs,pweights):
        i=(1<<a)|(1<<b)
        assert leading(Z[i])==(w,1)
        if a==0: add(Z[i],Z[15^i],-1)
    assert leading(top)==(sw,-2),(leading(top),sw)
    print('pair orders',pweights,'connected 4 numerator',leading(top),
          'free choices per source',sum(Z[0].values()))

def projection(edges,Z):
    # Test a finite-field specialization of the exact rational functions
    # to avoid decimal underflow. t=2/9, then powers of the same t on every wire.
    p=1000003
    t=2*pow(9,-1,p)%p
    q=pow(t,U,p)
    wt=[(a,b,pow(q,w,p)) for a,b,w in edges]
    tab=[0]*8
    for s in product([-1,1],repeat=12):
        sig=s[:3]+(1,)+s[3:]
        w=1
        for a,b,z in wt:
            w=w*(1+sig[a]*sig[b]*z)%p
        for j in range(8):
            v=w
            for i in range(3):
                if j>>i&1: v*=sig[i]
            tab[j]=(tab[j]+v)%p
    def val(A):
        return sum(k*pow(q,n,p) for n,k in Z[A].items())%p
    assert tab[0] and val(0)
    assert all(tab[j]*val(0)%p==tab[0]*val(j+(j.bit_count()%2)*8)%p for j in range(8))
    print('all 8 projected moments match, mod',p,[v*pow(tab[0],-1,p)%p for v in tab])

def main():
    e=model()
    geometry(e)
    for full in (False,True):
        z=flows(e if full else e[:-4])
        verify(z,[82]*6,172)
    projection(e,z)
    # Distinct even path extensions at a new common scale.
    B=17
    stretched=[(a,b,w*B+(2*(i-7) if 8<=i<14 else 14 if i==14 else 0))
               for i,(a,b,w) in enumerate(e)]
    verify(flows(stretched),[82*B+2*i for i in range(1,7)],172*B+14)

if __name__=='__main__':
    main()
