"""Exact certificates excluding the determinant-normalized Perron partner at every a>1."""
from Structure129 import P, block,det3
from flint import fmpq_poly,fmpq
from itertools import combinations

edges=[(0,3),(1,4),(2,5),(0,1),(1,2),(3,4),(4,5)]
weights=[sum(((s>>i)^(s>>j))&1==0 for i,j in edges) for s in range(64)]
powers=[P([0,1])**k for k in range(21)]
A=[[sum((powers[weights[u]+weights[i+8*j]+6-(u^(i+8*j)).bit_count()] for u in range(64)), P([])) for j in range(8)] for i in range(8)]
blocks=[]
for c,r in [(1,1),(1,-1),(-1,1),(-1,-1)]:
    B=block(A,c,r); n=len(B)
    tr=sum(B[i][i] for i in range(n)); co=[P([1]),-tr]
    if n==3:
        h=sum(B[i][i]*B[j][j]-B[i][j]*B[j][i] for i,j in combinations(range(3),2))
        co.extend([h,-det3(B)])
    blocks.append(co)
d=blocks[0][-1]*blocks[1][-1]*blocks[2][-1]*blocks[3][-1]

def sums(c,n):
    p=[P([len(c)-1])]
    for k in range(1,n+1):
        p.append(-sum((c[j]*p[k-j] for j in range(1,min(k,len(c)))),P([]))-
                 (k*c[k] if k<len(c) else 0))
    return p

def prod_result(vals,n):
    co=[P([1])]
    for k in range(1,n+1):
        q=-sum((co[j]*vals[k-j] for j in range(k)),P([]))
        c=q//k
        assert k*c == q
        co.append(c)
    return peval(co,d)

def peval(co,x):
    r=P([])
    for c in co:r=r*x+c
    return r

def sig(c): return int(c>0)-int(c<0)
def coefsigns(f):
    co=f(P([1,1]))
    return [sig(x) for x in co if x]

def positive_interval(f,lo,hi):
    """All Bernstein coefficients positive on closed [lo,hi] (Möbius parameterization)."""
    g=fmpq_poly(f)(fmpq_poly([lo,hi-lo]))
    rev=fmpq_poly(list(reversed(g.coeffs())))(fmpq_poly([1,1]))
    assert all(x>0 for x in rev.coeffs()) and rev.degree()==f.degree()
    return True

s0=sums(blocks[0],72)
off=[(s0[4*k]**2-s0[8*k])//2 for k in range(4)]
R=prod_result(off,3)
assert len(set(coefsigns(R)))==1
print('All pairs of distinct (++ ) roots have nonzero residual.')
for j,co in enumerate(blocks[1:],1):
    n=3*(len(co)-1)
    sj=sums(co,4*n)
    R=prod_result([s0[4*k]*sj[4*k] for k in range(n+1)],n)
    signs=coefsigns(R); changes=sum(x!=y for x,y in zip(signs,signs[1:]))
    if j==1:
        assert changes==0
        continue
    lo,hi,t,T= ((fmpq(167285,100000),fmpq(167286,100000),2070,213000)
                if j==2 else (fmpq(326951,100000),fmpq(326953,100000),28000000,23000000000))
    assert changes==1 and sig(fmpq_poly(R)(lo))==-sig(fmpq_poly(R)(hi))!=0
    # Negative at T gives an eigenvalue above T. Lower bound t for every
    # root of the candidate block follows from coefficients of -p(t-X).
    assert positive_interval(-peval(blocks[0],T),lo,hi)
    assert positive_interval(P([(T*t)**4])-d,lo,hi)
    if j==2:
        _,a,b,c=co
        for f in [-peval(co,t),3*t*t+2*t*a+b,-(3*t+a)]:
            assert positive_interval(f,lo,hi)
    else:
        assert positive_interval(-peval(co,t),lo,hi)
    print('Block',j,': all possible crossings lie in',lo,hi,'and Perron times candidate root exceeds d^(1/4) there.')

