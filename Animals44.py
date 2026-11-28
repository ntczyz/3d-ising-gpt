"""Exact linked spatial animals for the longitudinal kink expansion; horizontal coupling stays unexpanded."""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache


def norm(a):
    if not a:return ()
    x=min(v[0] for v in a); y=min(v[1] for v in a)
    return tuple(sorted((i-x,j-y) for i,j in a))
def nbr(i,j):return ((i+1,j),(i-1,j),(i,j+1),(i,j-1))
def animals(m):
    curr={((0,0),)}
    for _ in range(m):
        yield sorted(curr)
        curr={norm((*a,b)) for a in curr for p in a for b in nbr(*p) if b not in a}
def coefficients(r,D):
    @lru_cache(None)
    def rootlog(a):
        n=len(a);N=1<<n
        bonds=[(1<<i)|(1<<j) for i,j in combinations(range(n),2) if a[j] in nbr(*a[i])]
        d=[r**(4*s.bit_count()-2*sum(s&e==e for e in bonds)) for s in range(N)]
        f=[[F(0)]*(D+1) for _ in range(N)];f[0][0]=1
        lam=[F(1)]+[F(0)]*D
        for k in range(1,D+1):
            lam[k]=sum(f[s][k-s.bit_count()] for s in range(1,N) if s.bit_count()<=k)
            for s in range(1,N):
                if k%2!=s.bit_count()%2:continue
                t=sum(f[j][k-(j^s).bit_count()] for j in range(N) if j!=s and (j^s).bit_count()<=k)
                f[s][k]=(d[s]*t-sum(lam[j]*f[s][k-j] for j in range(1,k+1)))/(1-d[s])
        log=[F(0)]*(D+1)
        for k in range(1,D+1):
            log[k]=lam[k]-sum(j*log[j]*lam[k-j] for j in range(1,k))/F(k)
        return log
    total=[F(0)]*(D+1); contributions={}
    for group in animals(D//2):
        for a in group:
            out=rootlog(a)[:]
            for k in range(1,len(a)):
                for part in combinations(a,k):
                    sub=contributions.get(norm(part))
                    if sub:
                        out=[v-w for v,w in zip(out,sub)]
            assert all(v==0 for v in out[:2*len(a)])
            contributions[a]=out
            total=[v+w for v,w in zip(total,out)]
    b=r**4;c=r**6
    A=b/(1-b)
    B=-b*b/(1-b)**3-A*A/2+2*(1+b)*(c-b*b)/((1-b)**3*(1-c))
    assert total[2]==A and total[4]==B
    return total
if __name__=='__main__':
    r=F(25,39) # tanh horizontal K=7/32
    out=coefficients(r,10)
    for k in range(2,11,2):print(k,out[k],float(out[k]))

