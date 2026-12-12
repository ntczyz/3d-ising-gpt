"""Integer certificates for the oriented incidence matrix of the two coarse models.
m,n,p >= 3. Columns indexed by B. Normalization fixes q_b(000)=+1.
"""
from itertools import combinations,product
from collections import Counter,defaultdict
from math import prod,comb
import random
from pathlib import Path
import json

def cells(s): return product(*map(range,s))
def pt(b,x,s): return tuple((b[i]-((x>>i)&1))%s[i] for i in range(3))
def nextpt(a,i,s): return tuple((v+(i==j))%s[j] for j,v in enumerate(a))

def matrix(s,q):
    rows=defaultdict(dict)
    cols=defaultdict(dict)
    for b in cells(s):
        for x in range(8):
            a=pt(b,x,s)
            rows[a][b]=cols[b][a]=q[b][x]
    return rows,cols

def gram(cols):
    G=Counter()
    for col in cols.values():
        for a,c in combinations(sorted(col),2):
            G[a,c]+=col[a]*col[c]
    return G

def bonds(s,G):
    return {(a,i):G[tuple(sorted((a,nextpt(a,i,s))))] for a in cells(s) for i in range(3)}

def special(s,u):
    return {(i,j,k):tuple((-1)**(((x>>1)&1)*(k+u[i])+((x>>2)&1)*(j+u[i])) for x in range(8))
            for i,j,k in cells(s)}

def deformations(s):
    # t_x=a(y,z), t_y=b(x,z), t_z=c(x,y).
    m,n,p=s
    for f in product((0,1),repeat=m+n+p):
        X,Y,Z=f[:m],f[m:m+n],f[m+n:]
        # X=b(i,0), Y=a(j,0), Z[0]=c(0,0), Z[k>0]=a(0,k)
        d={}
        for i,j,k in cells(s):
            dk=Z[k]^Y[0] if k else 0
            x=Y[j]^dk
            y=X[i]^dk
            z=Z[0]^X[i]^X[0]^Y[j]^Y[0]
            d[i,j,k]=tuple(1-2*b for b in (0,x,y,z,z,y,x,0))
        yield d

def flip(q,d):
    return {k:tuple(x*y for x,y in zip(q[k],d[k])) for k in q}

def key(q): return tuple(q[k] for k in sorted(q))

def traceK(seq):
    # Exact 1D periodic chain with exp(K)=2, scaled by 2^sum(abs(J)).
    a,b=1,0
    for w in seq:
        p=1<<(abs(w)+w)
        q=1<<(abs(w)-w)
        a,b=p*a+q*b,q*a+p*b
    return 2*a

def family(s):
    m,n,p=s
    assert n%2==p%2==0 and min(s)>=3
    base=special(s,(0,)*m)
    G=gram(matrix(s,base)[1])
    E=bonds(s,G)
    assert all(w==(4 if axis==0 else 0) for (_,axis),w in E.items())
    wanted=set()
    total=0
    zz=Counter()
    for u in product((0,1),repeat=m):
        q=special(s,u)
        wanted.add(key(q))
        rows,cols=matrix(s,q)
        assert gram(cols)==G
        P=bonds(s,gram(rows))
        assert all(w==(4 if i==0 and u[a[0]]==u[(a[0]+1)%m] else 0) for (a,i),w in P.items())
        d=sum(x!=y for x,y in zip(u,u[1:]+u[:1]))
        zz[d]+=1
        if not u[0]:
            forB=prod(traceK([P[((i,j,k),0)] for i in range(m)]) for j,k in cells((n,p)))
            total+=forB << (4*d*n*p)
    assert all(zz[d]==2*comb(m,d) for d in range(0,m+1,2))
    # C=(2^8+1)/2^5, S=(2^8-1)/2^5. Each B-chain is scaled by 2^(4m).
    C,S=257,255
    all_intact=(C**m+S**m)**(n*p)
    check=all_intact+sum(comb(m,d)*(C**(m-d)*32**d)**(n*p) for d in range(2,m+1,2))
    assert check==total
    exhaustive=sum(s)<=12
    count=0
    if exhaustive:
        for t in deformations(s):
            v=flip(base,t)
            if gram(matrix(s,v)[1])==G:
                count+=1
                wanted.remove(key(v))
        assert not wanted and count==2**m
    return dict(half=s,table={d:c//2 for d,c in zz.items()},all_line_parameters_checked=exhaustive,
           normalized_signs=2**m,orbits=2**(m-1),total_numerator=all_intact*check,
           denominator_power_of_two=8*prod(s)+1)

def more():
    rng=random.Random(170)
    s=(3,3,3)
    tests=[]
    for _ in range(3):
        q={k:(1,)+tuple(rng.choice((-1,1)) for _ in range(7)) for k in cells(s)}
        G=gram(matrix(s,q)[1])
        counts=[0,0]
        for d in deformations(s):
            z=gram(matrix(s,flip(q,d))[1])
            counts[0]+=all(z[k]==g for k,g in G.items() if sum(i!=j for i,j in zip(*k))>=2)
            counts[1]+=z==G
        assert counts[0]>=counts[1]>0
        tests.append(counts)
    return tests

if __name__=='__main__':
    rows=[]
    for s in [(3,4,4),(4,4,4),(5,4,6),(7,6,4)]:
        r=family(s)
        print(s,r['orbits'],r['table'],flush=True)
        rows.append(r)
    d=more()
    print(d,flush=True)
    Path(__file__).with_suffix('.json').write_text(json.dumps(dict(exact=rows,random_tests=d),indent=1)+'\n')

