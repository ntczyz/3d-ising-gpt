"""[z^8] log P / V, with the three axis variables kept separate.
No floating point. 8-source branch: complete 4+4 incident bonds by syndrome.
6-source branch: enumerate disjoint terminal paths of all allowed lengths.
0-source branch: simple 8-cycles and two-plaquette exclusion.
"""
from collections import Counter,defaultdict
from itertools import product,combinations,combinations_with_replacement
from functools import lru_cache
from fractions import Fraction as Q
from Octets193 import O,neigh,sphere,mask,dist,allsets,parity,stabilizer
from Spokes193 import lattice,xormul
from Grid193 import save

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def axes(edges):
    return tuple(sum(u[i]!=v[i] for u,v in edges) for i in range(3))
def serial(c):
    return {''.join(str(x) for x in k):str(v) for k,v in sorted(c.items()) if v}
def value(c):
    return sum(c.values()),sum(v*(-1)**(k[1]//2) for k,v in c.items() if not k[2])
def even(L):
    assert L>=8
    hits=Counter()
    near=lru_cache(None)(lambda v:neigh(L,v))
    def walk(path):
        if len(path)==8:
            if O in near(path[-1]):
                hits[axes(list(zip(path,path[1:]+[O])))]+=1
            return
        for u in near(path[-1]):
            if u not in path and dist(L,u,O)<=8-len(path):walk(path+[u])
    walk([O])
    h=Counter({d:Q(n,16) for d,n in hits.items()})
    pairs=Counter()
    for i in range(3):
        # subtract a repeated plaquette and two distinct plaquettes sharing one edge
        same=tuple(4*int(j!=i) for j in range(3))
        pairs[same]-=Q(5,2)
        dif=tuple(2+2*int(j==i) for j in range(3))
        pairs[dif]-=4
    assert sum(hits.values())==3312+(6 if L==8 else 0)
    h.update(pairs)
    return h

def context(L):
    power,quad,_=lattice(L)
    @lru_cache(None)
    def syn(v):return power(mask(L,v),L//2-1)
    N=L*L
    m=(1<<N)-1
    lo=m//((1<<L)-1)
    hi=lo<<(L-1)
    def plane(v):
        return (((v&(m^hi))<<1)^((v&hi)>>(L-1))^((v&(m^lo))>>1)^((v&lo)<<(L-1))
              ^((v<<L)&m)^(v>>(N-L))^(v>>L)^((v<<(N-L))&m))
    def lift(source):
        y=0;v=0;w=0
        for i in range(1,L-1):
            v,w=w,((source>>(N*i))&m)^plane(w)^v
            y|=w<<(N*(i+1))
        assert power(y,1)==source
        return y
    stripe=((1<<(L**3))-1)//15*12
    assert power(stripe,1)==(1<<(L**3))-1
    def sign_for(S):
        s=xormul(mask(L,v) for v in S)
        y=lift(s)
        assert quad(y)==((s&stripe).bit_count()&1)
        def phase(t):
            # second source t has a single colour
            a=(-1)**(((s^t)&stripe).bit_count()+(y&t).bit_count())
            if L<=8:assert a==(-1)**quad(lift(s^t))
            return a
        return phase
    return syn,sign_for

def octet(L,S,ctx):
    syn,sign_for=ctx
    check=sign_for(S)
    def halves(V):
        table=defaultdict(list)
        opts=[[(mask(L,w),syn(w),j//2) for j,w in enumerate(neigh(L,v))] for v in V]
        for A,B,C,D in product(*opts):
            direction=(A[2],B[2],C[2],D[2])
            f=A[1]^B[1]^C[1]^D[1]
            table[f].append((A[0]^B[0]^C[0]^D[0],tuple(direction.count(i) for i in range(3))))
        return table
    left,right=halves(S[:4]),halves(S[4:])
    c=Counter()
    for h in left.keys()&right.keys():
        for (u,a),(v,b) in product(left[h],right[h]):
            t=u^v; k=t.bit_count()
            assert k in (0,6,8)
            sig=check(t)
            c[k,sig,add(a,b)]+=1
    return c

def six(L,ctx):
    _,sign_for=ctx
    near=lru_cache(None)(lambda v:neigh(L,v))
    @lru_cache(None)
    def paths(u,v,k):
        if not k:return ((),) if u==v else ()
        if dist(L,u,v)>k:return ()
        return tuple((tuple(sorted((u,t))),)+rest for t in near(u) for rest in paths(t,v,k-1))
    def joins(P):
        ans=set()
        def link(A,left,used):
            if not A:
                if not left:ans.add(used)
                return
            v=A[0]
            for j in range(1,len(A)):
                w=A[j];d=dist(L,v,w)
                R=A[1:j]+A[j+1:]
                m=sum(sum(a)%2 for a in R)
                cost=max(m,len(R)-m)
                for i in range(d,left-cost+1,2):
                    for extra in paths(v,w,i):
                        e=used.union(extra)
                        if len(e)==len(used)+i:link(R,left-i,e)
        link(P,8,frozenset())
        return Counter(axes(F) for F in ans)
    output={}
    radii=[1<<j for j in range(L.bit_length()-2)]
    for a in radii:
        S=sphere(L,O,a)
        phase=sign_for(S)
        if a==1:
            single=joins(S)
            output['6,0']=Counter({d:n*phase(0) for d,n in single.items()})
        adj=set(w for v in S for w in near(v))
        for b in radii:
            if b<a:continue
            freq=Counter(c for w in adj for c in sphere(L,w,b))
            for c,f in freq.items():
                if f<4:continue
                T=sphere(L,c,b)
                cache=joins(S+T)
                if not cache:continue
                sig=phase(xormul(mask(L,v) for v in T))
                key='6,6:%d,%d'%(a,b)
                bank=output.setdefault(key,Counter())
                for d,n in cache.items():bank[d]+=Q(sig*n,2 if a==b else 1)
    return output

def build_one(L):
    ctx=context(L)
    rows={'0,0':even(L)}
    rows.update(six(L,ctx))
    raw=Counter()
    for S in sorted(allsets(L)):
        g=stabilizer(L,S)
        d=1
        while all(all(x%(2*d)==0 for x in p) for p in S):d*=2
        for (k,sig,a),n in octet(L,S,ctx).items():
            raw[k,sig]+=Q(n,g*(2 if k==8 else 1))
            key='8,%s:d%d'%(k,d)
            rows.setdefault(key,Counter())[a]+=Q(sig*n,g*(2 if k==8 else 1))
    total=Counter()
    for name,tbl in sorted(rows.items()):
        print('L',L,name,*(str(x) for x in value(tbl)),serial(tbl),flush=True)
        total.update(tbl)
    iso,line=value(total)
    print('total',L,str(iso),str(line),serial(total),'gross',raw,flush=True)
    return dict(L=L,iso=str(iso),line=str(line),total=serial(total),
                rows={n:serial(t) for n,t in sorted(rows.items())},
                gross=sorted([k,s,str(v)] for (k,s),v in raw.items()))

def build():
    if not __debug__:raise RuntimeError('assertions required')
    return [build_one(L) for L in (8,16,32)]
if __name__=='__main__':save('Eighth193',build())
