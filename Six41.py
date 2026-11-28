"""Exterior powers for a normalized six-terminal boundary law, exact rational arithmetic."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd
from functools import reduce

def sign(a,b):
    return (-1)**sum(i>j for i in a for j in b)
def pf(A,s):
    if not s: return 1
    i,*rest=s
    return sum((-1)**j*A[i,k]*pf(A,rest[:j]+rest[j+1:]) for j,k in enumerate(rest))
S=tuple(range(6))
pairs=list(combinations(S,2))
fours=list(combinations(S,4))
def comp(s):
    return tuple(k for k in S if k not in s)
def decompose(m):
    A={s:m(s) for s in pairs}
    C={s:m(s)-pf(A,s) for s in fours}
    P={s:sign(s,comp(s))*C[comp(s)] for s in pairs}
    H=pf(P,S)
    R=m(S)-pf(A,S)-sum(A[s]*P[s] for s in pairs)
    adj={s:sign(s,comp(s))*pf(P,comp(s)) for s in pairs}
    assert all(pf(adj,s)==H*C[s] for s in fours) and pf(adj,S)==H**2
    if H:
        import math
        for u in [(float(R)+math.sqrt(float(R*R+4*H)))/(2*float(H)), -2/(float(R)+math.sqrt(float(R*R+4*H)))]:
            B={s:float(A[s])+u*float(adj[s]) for s in pairs}
            vals=[sum((-1)**sum(mask>>i&1 for i in s)*pf(B,s) for s in [(),*pairs,*fours,S])/64 for mask in range(64)]
            print("branch",round(min(B.values()),8),round(max(B.values()),8),round(min(vals),8),vals.index(min(vals)))
    return H,R
def state(p,q,dep):
    v=[1]+[0]*511
    edges=[(1<<i)|(1<<j) for i in range(9) for j in (i+1,i+3) if j<9 and (j==i+3 or i//3==j//3)]
    for _ in range(dep):
        for e in edges:v=[q*a+p*v[i^e] for i,a in enumerate(v)]
        v=[a*p**i.bit_count()*q**(9-i.bit_count()) for i,a in enumerate(v)]
        d=reduce(gcd,v);v=[i//d for i in v]
    return v

def compute(p,q,dep):
    v=state(p,q,dep)
    order=(0,1,2,5,4,3)
    return decompose(lambda s:Q(v[sum(1<<order[i] for i in s)],v[0]))
if __name__=='__main__':
    for dep in (1,2,3,5):
        for p,q in [(7,32),(1,2)]:
            H,R=compute(p,q,dep)
            print(dep,p,q,float(H),float(R))


