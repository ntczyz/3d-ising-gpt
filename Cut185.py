"""Two-point interface through relative order two; no table enters the recurrence.

Use python Cut185.py 6.  The arguments are optional.  All divisions exact.
A single cut has no 4-cycle, so up through six selected edges and nonempty
sources its graph is a forest.  Two caps sharing an edge are the negative
terms.  A four-source interface lasts one cut and is eliminated by the three
star-overlap cases in double().  The two subtractions there include both
square normalization and the previous-layer baseline feedback.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from functools import lru_cache
from pathlib import Path
import json
import sys

base = Path(__file__).resolve().parent
O = (0,0,0)


def pair(a,b):
    return (a,b) if a<b else (b,a)


def shell(j):
    return tuple((x,y,z) for x in range(-j,1) for y in range(-j,j+1)
                 for z in range(-j,j+1)
                 if abs(x)+abs(y)+abs(z)==j and (x,y,z)<O)


def next_vertices(a):
    for axis in range(3):
        for s in (-1,1):
            if a[axis]*s>=0:
                b=a[:axis]+(a[axis]+s,)+a[axis+1:]
                if b<O:
                    yield b


class Cut:
    def __init__(self,j):
        self.left, self.right = shell(j-1),shell(j)
        self.adj = {x:[] for x in self.left+self.right}
        self.beta,self.gamma = {},{}
        for x in self.left:
            for y in next_vertices(x):
                self.adj[x].append(y)
                self.adj[y].append(x)
        for verts,stars in ((self.left,self.beta),(self.right,self.gamma)):
            for x in verts:
                for a,b in combinations(self.adj[x],2):
                    t=pair(a,b)
                    assert t not in stars
                    stars[t]=x
        self.beta_n=self.nbrs(self.beta)
        self.gamma_n=self.nbrs(self.gamma)
        # Edge index for the opposite cap, by length.
        self.caps={}
        for l in (2,4):
            idx=defaultdict(list)
            for u in self.right:
                for path in self.paths(u,l):
                    v=path[-1]
                    if u<v:
                        es=frozenset(pair(x,y) for x,y in zip(path,path[1:]))
                        tag=((u,v),es)
                        for e in es:
                            idx[e].append(tag)
            self.caps[l]=idx

    @staticmethod
    def nbrs(stars):
        a=defaultdict(list)
        for (u,v),c in stars.items():
            a[u].append((v,c))
            a[v].append((u,c))
        return a

    def paths(self,x,n):
        stack=[(x,)]
        while stack:
            p=stack.pop()
            if len(p)==n+1:
                yield p
            else:
                for y in self.adj[p[-1]]:
                    if y not in p:
                        stack.append(p+(y,))

    def ordinary(self,P):
        a,b=P
        for u,v in product(self.adj[a],self.adj[b]):
            if u!=v:
                yield pair(u,v)

    def through(self,P,d):
        # Coefficient of q^d in the projected one-cut block before the
        # cross-cut subtraction.  d = 1 or 2.
        a,b=P
        c=Counter()
        n=2*d+2
        for l in range(1,n,2):
            pp=list(self.paths(b,n-l))
            for path in self.paths(a,l):
                for alt in pp:
                    if not any(v in path for v in alt):
                        c[pair(path[-1],alt[-1])]+=1
        for l in range(2,n,2):
            idx=self.caps[n-l]
            for path in self.paths(a,l):
                if path[-1]!=b:continue
                overlap=set()
                for u,v in zip(path,path[1:]):
                    overlap.update(idx.get(pair(u,v),()))
                for W,_ in overlap:
                    c[W]-=1
        return c


def solve(m):
    layers={j:Cut(j) for j in range(2,m+1)}

    @lru_cache(None)
    def exact(j,P,d):
        C=layers[j]
        if j==m:
            return sum(path[-1]==P[1] for path in C.paths(P[0],2*d+2))
        value=sum(exact(j+1,U,d) for U in C.ordinary(P))
        for i in range(1,d+1):
            value+=sum(w*exact(j+1,U,d-i) for U,w in C.through(P,i).items() if w)
        if d==2:
            value+=double(j,P)
            if j==2:
                # First inserted spin has three length-four squares.
                value-=3*exact(j,P,0)
        return value

    @lru_cache(None)
    def tail(j,V):
        # Return unrestricted suffix mass and its incidences with output
        # vertices, allowing the 1/3 multiplicity correction at a degree 3.
        C=layers[j]
        if j==m:
            return int(V in C.gamma),{}
        total=0
        seen=Counter()
        for W in C.ordinary(V):
            t=exact(j+1,W,0)
            total+=t
            for w in W:
                seen[w]+=t
        return total,seen

    def double(j,P):
        # Multiply by 9 for both star-center factors.  At the terminal
        # interface either of two unordered cap stars can be named first.
        C=layers[j]
        B=layers[j+1]
        sq=C.beta.keys() & B.gamma.keys()
        s=0
        for U in C.ordinary(P):
            z,hit=tail(j+1,U)
            # Same pair of star leaves.  Distant squares give zero here.
            for T in sq:
                b=0 if T[0] in U or T[1] in U else (1 if C.beta[T] in P else 3)
                c=3*z-2*hit.get(B.gamma[T],0)
                s+=b*c-9*z
            # Disjoint star leaves.  The subtraction has no disjointness
            # restriction and removes a factorized close-and-reopen term.
            if U in B.gamma:
                for V,center in C.beta.items():
                    z,hit=tail(j+1,V)
                    b=0 if V[0] in U or V[1] in U else (1 if center in P else 3)
                    c=3*z-2*hit.get(B.gamma[U],0)
                    s+=b*c-9*z
            # A common leaf r.  The unchanged path passes through h.
            for u,h in (U,U[::-1]):
                for r,w in B.gamma_n.get(u,()):
                    if r==h:continue
                    for v,a in C.beta_n.get(r,()):
                        if v in U:continue
                        z,hit=tail(j+1,pair(v,h))
                        s+=(1 if a in P else 3)*(3*z-2*hit.get(w,0))
        divisor=18 if j+1==m else 9
        assert s%divisor==0
        return s//divisor

    result=[sum(exact(2,P,d) for P in combinations(shell(1),2)) for d in range(3)]
    exact.cache_clear()
    tail.cache_clear()
    return result


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    n=int(sys.argv[1]) if len(sys.argv)>1 else 6
    assert n>=2
    ref=base/'Check182.json'
    old={v['m']:v['gain'] for v in json.loads(ref.read_text(encoding='utf8'))['checks']} if ref.exists() else {}
    ref=base/'Cases184.json'
    prior={v['m']:[v['N'],v['A']] for v in json.loads(ref.read_text(encoding='utf8'))} if ref.exists() else {}
    rows=[]
    for m in range(2,n+1):
        gain=solve(m)
        print(m,gain,flush=True)
        if m in old:
            assert gain==old[m],(m,gain,old[m])
        if m in prior:
            assert gain[:2]==prior[m]
        N,A,B=gain
        residual=B-32*m*(m-1)*N-8*(m+1)*(A-8*m*N)
        rows.append(dict(m=m,gain=gain,drift_numerator=residual,
                         drift_denominator=m*N,after_88=residual-88*m*N))
    (base/'Cut185.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8')
