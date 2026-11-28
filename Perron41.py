"""Outward rounded intervals propagate free/wired moment brackets for the tube Perron state."""
from itertools import permutations
from Six41 import S,pairs,fours,comp,sign,pf
Q=1<<150
class I:
    def __init__(self,lo,hi=None):
        self.lo,self.hi=(lo*Q,lo*Q) if hi is None else (lo,hi)
    def __neg__(a):return I(-a.hi,-a.lo)
    def __add__(a,b):
        if not isinstance(b,I): b=I(b)
        return I(a.lo+b.lo,a.hi+b.hi)
    __radd__=__add__
    def __sub__(a,b):return a+-b
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if not isinstance(b,I): b=I(b)
        t=[x*y for x in (a.lo,a.hi) for y in (b.lo,b.hi)]
        return I(min(t)//Q,-((-max(t))//Q))
    __rmul__=__mul__
    def reciprocal(a):
        assert a.lo>0 or a.hi<0
        return I(Q**2//a.hi,-((-Q**2)//a.lo))

def endpoints(p,q,n):
    edges=[(1<<i)|(1<<j) for i in range(9) for j in (i+1,i+3) if j<9 and (j==i+3 or i//3==j//3)]
    diag=[p**i.bit_count()*q**(9-i.bit_count()) for i in range(512)]
    def step(w):
        for e in edges:w=[q*a+p*w[i^e] for i,a in enumerate(w)]
        return [a*b for a,b in zip(diag,w)]
    lo=[1]+[0]*511
    hi=[int(i.bit_count()%2==0) for i in range(512)]
    for _ in range(n):lo,hi=step(lo),step(hi)
    out=[I(a*Q//lo[0],-((-b*Q)//hi[0])) for a,b in zip(lo,hi)]
    assert all(x.lo<=x.hi for x in out)
    return out

def rule(v,o):
    m=lambda s:v[sum(1<<o[i] for i in s)]
    A={s:m(s) for s in pairs}
    P={s:sign(s,comp(s))*(m(comp(s))-pf(A,comp(s))) for s in pairs}
    H=pf(P,S)
    if H.hi<0:return 'H'
    if H.lo<=0:return None
    R=m(S)-pf(A,S)-sum(A[s]*P[s] for s in pairs)
    d={s:sign(s,comp(s))*pf(P,comp(s)) for s in pairs}
    sr,pr=R*H.reciprocal(),-H.reciprocal()
    def fails(c,l):
        return (c*c+c*l*sr+l*l*pr).hi<0 or (2*c+l*sr).hi<0
    if any(fails(A[s],d[s]) for s in pairs):return 'pair'
    for i,j,k,l in fours:
        for a,b,c,e in [(i,j,k,l),(i,l,j,k)]:
            terms=[((a,b),(c,e),1),((i,k),(j,l),-1)]
            c0=sum(f*A[x]*A[y] for x,y,f in terms)
            c1=sum(f*(A[x]*d[y]+d[x]*A[y]) for x,y,f in terms)
            c2=sum(f*d[x]*d[y] for x,y,f in terms)
            if fails(c0-c2*pr,c1+c2*sr):return 'GKS'
    return None
if __name__=='__main__':
    from collections import Counter
    for p,q in [(7,32),(1,2)]:
        for n in (10,20,40,80,160):
            v=endpoints(p,q,n)
            obs=Counter(rule(v,(0,)+s) for s in permutations((1,2,5,4,3)) if s[0]<s[-1])
            print(p,q,n,obs,flush=True)
            if obs[None]==0:break
