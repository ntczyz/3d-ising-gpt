"""GF(2) witnesses for separated negative signs in the physical port expansion."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import json


def low(mask):
    while mask:
        v = mask & -mask
        yield v.bit_length()-1
        mask ^= v


class Torus:
    def __init__(self, sides):
        self.sides = sides
        self.sites = list(product(*map(range,sides)))
        self.size = len(self.sites)
        self.index = {v:i for i,v in enumerate(self.sites)}
        self.edges = []
        self.map = []
        self.ends = [[0]*8 for _ in range(2*self.size)]
        for i,pt in enumerate(self.sites):
            for x in range(8):
                target = tuple((n+((x>>j)&1))%sides[j] for j,n in enumerate(pt))
                b = self.size + self.index[target]
                self.ends[i][x] = self.ends[b][x^7] = len(self.edges)
                self.edges.append((i,b,x))
                self.map.append(((8+x) << (4*i)) | ((15-x) << (4*b)))
        self.pivots = {}
        self.null = []
        for i,r in enumerate(self.map):
            p,y = self.solve(r,1<<i)
            if p:
                self.pivots[p.bit_length()-1] = (p,y)
            else:
                self.null.append(y)

    def solve(self, tag, word=0):
        while tag:
            j=tag.bit_length()-1
            if j not in self.pivots:
                break
            r,w=self.pivots[j]
            tag ^= r
            word ^= w
        return tag,word

    def residual(self,tag):
        word = 0
        for k in sorted(self.pivots,reverse=True):
            if (tag>>k)&1:
                r,w=self.pivots[k]
                tag ^= r
                word ^= w
        return tag,word

    def tag(self,z):
        out=0
        for i in low(z):
            out ^= self.map[i]
        return out

    def char(self,r):
        x=0
        for i,slots in enumerate(self.ends):
            v=(r>>(4*i))&15
            x ^= 1<<slots[v&7]
            if v<8:
                x ^= 1<<slots[0]
        return x

    def supported(self,a,r):
        for i in range(2*self.size):
            f,g=(a>>(4*i))&15,(r>>(4*i))&15
            if f>=8:
                return False
            if f and 0<g<8 and not (g==f and g in (1,2,4)):
                return False
        return True

    def small(self,max_weight=3):
        candidates = [(v<<(4*i),i) for i in range(2*self.size) for v in range(1,16)]
        def reduce(w):
            a,i=w
            rem,z=self.residual(a)
            return i,a,rem,z
        table=[reduce(w) for w in candidates]
        lookup=defaultdict(list)
        for i,a,rem,z in table:
            lookup[rem].append((i,a,z))
        assert not lookup[0]
        results=[]
        for ix,(i,a,rem,z) in enumerate(table):
            for j,b,w in lookup[rem]:
                if j>i: results.append((a^b,z^w))
            if max_weight<3: continue
            for j,b,q,w in table[ix+1:]:
                if j>i:
                    for k,c,y in lookup.get(rem^q,()):
                        if k>j: results.append((a^b^c,z^w^y))
        for r,w in results:
            assert self.tag(w)==r
        return results


def count(sides):
    T=Torus(sides)
    allr=T.small()
    assert len(allr)==len({r for r,_ in allr})
    one=set(T.map)
    two={T.map[i]^T.map[j] for row in T.ends for i,j in combinations(row,2)}
    assert len(one)==8*T.size and len(two)==56*T.size
    assert not one&two and {r for r,_ in allr}==one|two
    assert all(T.char(r)==0 for r in T.map)
    # At a two-edge middle vertex every possible admissible linear residual
    # is constant along the unit vector of its own tag.
    for x,y in combinations(range(8),2):
        d=x^y
        h=(1<<x)^(1<<y)^1^(1<<d)
        if d in (1,2,4):
            assert all(((h>>i)^(h>>(i^d)))&1==0 for i in range(8))
    print('at most three sites',sides,len(one),len(two),flush=True)
    return dict(coarse=sides,single=len(one),two_edge=len(two),rank=len(T.pivots))


def support(T,a):
    return [(i//T.size,*T.sites[i%T.size],(a>>(4*i))&15) for i in range(2*T.size)
            if (a>>(4*i))&15]


def distance(T,X,Y):
    return max(min(abs(2*(a-b)-X[0]+Y[0]),2*n-abs(2*(a-b)-X[0]+Y[0]))
               for n,a,b in zip(T.sides,X[1:4],Y[1:4]))


def one_patch(T,d,a):
    count=1 if d==0 else 2*d
    stride=T.sides[1]
    C=set(range(count))
    F={(i+(1-d if d else 0))%stride for i in range(count)}
    z=u=0
    for i,(s,t,_) in enumerate(T.edges):
        A=T.sites[s]
        L=T.sites[t-T.size]
        if L[0]==a and A[1] in C and A[2] in C:
            z |= 1<<i
        if A[0]==a and L[1] in F and L[2] in F:
            u |= 1<<i
    f,r=T.tag(z),T.tag(u)
    l,h=support(T,f),support(T,r)
    assert len(l)==len(h)==4 and all(p[0]==1 and p[4]==1 for p in l)
    assert all(p[0]==0 and p[4]==1 for p in h)
    assert T.supported(f,r)
    ch=T.char(r)
    assert all((v&ch).bit_count()%2==0 for v in T.null)
    assert (z&ch).bit_count()%2==1
    f0,z0=T.solve(f)
    assert f0==0 and (z0&ch).bit_count()%2==1
    return z,u


def family(d,m=1):
    T=Torus((4*d*m,4*d,4*d) if d else (2,2,2))
    basis=[one_patch(T,d,4*d*i) for i in range(m)]
    Z,U=[0],[0]
    for z,u in basis:
        Z += [v^z for v in Z]
        U += [v^u for v in U]
    for i,z in enumerate(Z):
        for j,u in enumerate(U):
            L,r=T.tag(z),T.tag(u)
            assert len(support(T,L))==4*i.bit_count()
            assert len(support(T,r))==4*j.bit_count()
            assert T.supported(L,r)
            assert ((z&T.char(r)).bit_count()^(i&j).bit_count())&1==0
    l,h=support(T,T.tag(Z[-1])),support(T,T.tag(U[-1]))
    sep=min(distance(T,x,y) for x,y in combinations(l+h,2))
    assert sep==max(2*d-1,1)
    print('witness',T.sides,'separation',sep,'rank',len(Z),flush=True)
    data=dict(coarse=T.sides,d=d,copies=m,rank=len(Z),pairwise_distance=sep,
              primal=l,dual=h,nullity=len(T.null))
    if not d:
        data.update(z=hex(Z[1]),u=hex(U[1]),lifted_character=hex(T.char(T.tag(U[1]))))
    return data


def main():
    out=dict(small=[count(s) for s in [(2,2,2),(2,3,2),(3,3,3),(4,4,4)]],
             witnesses=[family(0),family(1),family(2),family(1,3)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')


if __name__=='__main__':
    main()


