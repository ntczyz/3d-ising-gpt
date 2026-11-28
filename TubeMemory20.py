"""Bounds on every continuation of a fixed-width tube by conditioning its bottom row."""
from fractions import Fraction
from itertools import combinations
from mpmath import iv

HORIZONTAL = [(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]
TOP = [0,1,3,2]  # O,X,Y,E, their positions over the full six-spin sheet
TOP_EDGES = [(0,1),(0,2)]
SOURCES = [(),(0,1,2,3),(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]
def unequal(s,i,j): return ((s>>i)^(s>>j))&1

def interval(h,a,b):
    # q=a/b=e^(2K). All moments are sign-flip even, so 32 rows suffice.
    power=[a**(6-k)*b**k for k in range(7)]
    fac=[a**(7-k)*b**k for k in [sum(unequal(s,i,j) for i,j in HORIZONTAL) for s in range(32)]]
    trans=[[fac[v]*(power[(s^v).bit_count()]+power[6-(s^v).bit_count()]) for v in range(32)] for s in range(32)]
    vals=[]
    for s in range(32):
        terms=[]
        for k in range(16):
            diff=sum(unequal(k,i,j) for i,j in TOP_EDGES)+sum(((s>>u)^(k>>i))&1 for i,u in enumerate(TOP))
            terms.append(power[diff])
        vals.append([sum(w*(-1)**sum((k>>i)&1 for i in src) for k,w in enumerate(terms)) for src in SOURCES])
    # Normalization of every step is shared by all columns and cancels.
    for _ in range(h-1):
        vals=[[sum(w*row[i] for w,row in zip(weights,vals)) for i in range(8)] for weights in trans]
    return [(min(Fraction(row[i],row[0]) for row in vals),max(Fraction(row[i],row[0]) for row in vals)) for i in range(1,8)]
def all_depth(h):
    # Evaluate exactly at t=9/41 so q=25/16. The deep lower region of the
    # actual zero-field ferromagnet induces a convex mixture of conditional rows.
    t=Fraction(9,41)
    pairs=interval(h,25,16)
    # GKS after mixing, even though pinned mixed-sign bottom rows may have
    # correlations of either sign.
    pairs=[(max(Fraction(0),l),min(Fraction(1),u)) for l,u in pairs]
    (q,Q),(a,A),(b,B),(c,C),(d,D),(e,E),(f,F)=pairs
    low=q-A*B-C*D+e*f
    high=Q-a*b-c*d+E*F
    candidates=[t*n/(1+t*g) for n in (low,high) for g in (d,D)]
    return min(candidates),max(candidates)
if __name__=='__main__':
    scale=10**30
    for h in (3,6,12,20):
        l,u=all_depth(h)
        print(h,l.numerator*scale//l.denominator,-((-u.numerator*scale)//u.denominator),'in units 1e-30',flush=True)
        if h==20:
            assert u-l<Fraction(1,10**18)

