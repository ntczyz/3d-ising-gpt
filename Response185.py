"""Two derivatives of the centered conditional transfer on the actual past.
Inputs: cubic lattice geometry only. All computations are integers.
Each monomial in the spins is an xor bitset. No shell subsets are enumerated.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json,sys

root=Path(__file__).resolve().parent
O=(0,0,0)
def norm(v):return sum(map(abs,v))
def adjacent(x):
    for i in range(3):
        for d in (-1,1):
            v=x[:i]+(x[i]+d,)+x[i+1:]
            if v<O:yield v

def bits(mask):
    while mask:
        b=mask & -mask
        yield b
        mask-=b

def scaled(f,g,c=1):
    if c:
        for key,v in g.items():
            f[key]+=c*v

def mul(f,g):
    z=Counter()
    for a,p in f.items():
        for b,r in g.items():
            z[a^b]+=p*r
    return {h:v for h,v in z.items() if v}

def evaluate(M):
    shells=[[] for _ in range(M+1)]
    shells[1]=sorted(adjacent(O))
    for j in range(2,M+1):
        shells[j]=sorted({v for x in shells[j-1] for v in adjacent(x) if norm(v)==j})
        assert len(shells[j])==2*j*j+1
    ans=[]
    # The initial observable at radius one is sigma1*sigma2+... .
    row=[Counter({3:1,5:1,6:1}),Counter(),Counter()]
    for j in range(2,M+1):
        left=shells[j-1]
        right=shells[j]
        pos={1<<i:v for i,v in enumerate(left)}
        rev={v:k for k,v in pos.items()}
        idx={v:1<<i for i,v in enumerate(right)}
        parents={a:{v for v in adjacent(x) if norm(v)==j-2} for a,x in pos.items()}
        R={}
        B={}
        L={}; H={}; W={}
        for a,x in pos.items():
            # R and B are [q], [q^2] of the two-point function in P_(j-1).
            R[a]=Counter(rev[v] for u in parents[a] for v in adjacent(u)
                         if v in rev and v!=x)
            B[a]=Counter()
            for u in parents[a]:
                for v in adjacent(u):
                    if v==x:continue
                    for w in adjacent(v):
                        if w==u or norm(w)>j-1:continue
                        for y in adjacent(w):
                            if y in rev and y!=x and y!=v:B[a][rev[y]]+=1
            daughters=[idx[v] for v in adjacent(x) if v in idx]
            def elm(k):
                return {sum(i):1 for i in combinations(daughters,k)}
            l=elm(1); e2=elm(2)
            h=Counter(elm(3));scaled(h,mul(l,e2),-1)
            w=Counter(elm(5));scaled(w,mul(h,e2),-1);scaled(w,mul(l,elm(4)),-1)
            L[a]=l;H[a]=h;W[a]=w

        @lru_cache(None)
        def terminal(mask):
            if not mask:return (1,0,0)
            if mask.bit_count()!=2:return (0,0,0)
            i,k=bits(mask)
            x,y=right[i.bit_length()-1],right[k.bit_length()-1]
            p=[u for u in adjacent(x) if u in rev]
            q=[w for w in adjacent(y) if w in rev]
            short=len(set(p)&set(q))
            long=sum(1 for u in p for w in q if u!=w for v in adjacent(u)
                     if v!=x and v!=y and sum(abs(b-c) for b,c in zip(v,w))==1)
            return (0,short,long)

        out=[Counter(),Counter(),Counter()]
        def emit(poly,degree,factor):
            if not factor:return
            # At the cap only the empty character is read at degree two.
            dest=out[degree]
            for mask,value in poly.items():
                if mask.bit_count()<=2 or (degree==1 and mask.bit_count()==4):
                    dest[mask]+=factor*value

        for mask in set().union(*row):
            x,y,z=(v[mask] for v in row)
            if not (x or y or z):continue
            if mask.bit_count()==4:
                assert not x and not z
                a,b,c,d=tuple(bits(mask))
                emit(mul(mul(L[a],L[b]),mul(L[c],L[d])),2,y)
                for i,k in combinations((a,b,c,d),2):
                    r,s=bits(mask^i^k)
                    if R[r][s]:emit(mul(L[i],L[k]),2,y*R[r][s])
                continue
            a,b=bits(mask)
            base=mul(L[a],L[b])
            for degree,t in enumerate((x,y,z)):
                emit(base,degree,t)
            if not (x or y):continue
            first=Counter(mul(H[a],L[b]))
            scaled(first,mul(L[a],H[b]))
            for p,r in ((a,b),(b,a)):
                for c,val in R[p].items():
                    if c!=r:scaled(first,mul(L[r],L[c]),val)
            emit(first,1,x);emit(first,2,y)
            if not x:continue
            second=Counter(mul(W[a],L[b]))
            scaled(second,mul(L[a],W[b]))
            scaled(second,mul(H[a],H[b]))
            # Overlapping pairs U and A=ab, excluding U=A.
            for p,r in ((a,b),(b,a)):
                for c in set(R[p])|set(B[p])|set(R[r]):
                    if c==r or c==p:continue
                    if R[p][c]:
                        scaled(second,mul(H[r],L[c]),R[p][c])
                        scaled(second,mul(L[r],H[c]),R[p][c])
                    u=mul(L[r],L[c])
                    scaled(second,u,B[p][c]-R[a][b]*R[r][c])
                    if R[r][c]:scaled(second,mul(base,u),-R[r][c])
            scaled(second,base,-R[a][b]**2)
            if R[a][b]:scaled(second,mul(base,base),-R[a][b])
            # Two cross pairings. Shared star has been counted three times in
            # the four-point moment, so subtract two copies once per subset.
            for c,v in R[a].items():
                if c==b:continue
                for d,u in R[b].items():
                    if d!=a and c!=d:scaled(second,mul(L[c],L[d]),v*u)
            for t in parents[a]&parents[b]:
                available=[rev[v] for v in adjacent(t) if v in rev and rev[v] not in (a,b)]
                for c,d in combinations(available,2):scaled(second,mul(L[c],L[d]),-2)
            emit(second,2,x)
        val=[t.pop(0,0) for t in out]
        for degree in (0,1):
            for mask,h in out[degree].items():
                if not h or mask.bit_count()!=2:continue
                _,r,s=terminal(mask)
                val[degree+1]+=r*h
                if degree==0:val[2]+=s*h
        raw=val[2]
        if j>2:val[2]-=3*val[0]
        N,A,C=val
        if j<=5:
            assert val=={2:[3,3,0],3:[19,67,1],4:[125,1134,5347],5:[857,13732,134875]}[j],(j,val)
        rho=A-8*j*N
        second_centered=C-(32*j*(j-1)+88*j)*N-8*(j+1)*rho
        ans.append(dict(m=j,N=N,A=A,C=C,raw=raw,rho_num=rho,second_num=second_centered))
        print(j,N,A,C,round(second_centered/N,6),flush=True)
        row=out
        terminal.cache_clear()
    return ans

if __name__=='__main__':
    assert __debug__
    n=int(sys.argv[1]) if len(sys.argv)>1 else 8
    ans=evaluate(n)
    (root/'Response185.json').write_text(json.dumps(ans,indent=2)+'\n',encoding='utf8')

