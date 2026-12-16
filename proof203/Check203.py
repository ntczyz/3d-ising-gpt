"""Independent checks on a periodic 2x2x2 labelled torus, including parallel edges.
Ordinary arithmetic is exact. No random samples, arithmetic fits or infinite-volume inference.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
import sys,json
here=Path(__file__).resolve().parent
sites=range(8)
states=range(256)
ed=[(i,1<<d) for i in sites for d in range(3)]
pattern=[(0,1),(0,2),(2,1)]  # three edges, not a plane cycle
def crossed(s,e):
    i,d=e
    return ((s>>i)^(s>>(i^d)))&1
def cut(s):
    m=sum(crossed(s,e) for e in ed)
    assert not m%2
    return m//2
deg=[cut(s) for s in states]
freq=[s.bit_count() for s in states]
dmax=max(deg)
def touches(T,D):
    return sum(1<<j for j in sites if any(crossed(D,(a^j,d)) for a,d in T))
def fixed(hazard,x):
    # Enumerate the spins for every set S of translated constraints.
    w=[x.numerator**k*x.denominator**(dmax-k) for k in deg]
    z=0;marked=0;vals=[];coefs=defaultdict(Q)
    for S in states:
        total=ev=0
        c=[0]*4
        for D in states:
            if hazard[D]&S:continue
            total+=w[D]
            if not (hazard[D]&1):ev+=w[D]
            if freq[D]<=3:c[freq[D]]+=w[D]
        assert total and ev
        if S==0:z,marked=total,ev
        vals.append(Q(ev,total))
        f=[Q(a,c[0]) for a in c]
        y=[Q()]
        for k in (1,2,3):
            # log derivative recurrence k [z^k] log Z
            y.append(k*f[k]-sum(y[i]*f[k-i] for i in range(1,k)))
            coefs[k,freq[S]]+=y[k]/(8*k)
    return Q(marked,z),vals,coefs

def connected(U):
    v=U & -U
    while True:
        nxt=v
        for i in sites:
            if v>>i&1:
                for d in (1,2,4):nxt|=1<<(i^d)
        nxt&=U
        if nxt==v:return v==U
        v=nxt

def rooted(hazard):
    # Logarithm first, then count DISTINCT translations across the whole tuple.
    # Only connected supports containing the fixed origin are enumerated.
    Ds=[[s for s in states if freq[s]==k] for k in range(4)]
    a=defaultdict(Q);wrong=defaultdict(Q)
    for r in (1,2,3):
        for lens in product(range(1,4),repeat=r):
            k=sum(lens)
            if k>3:continue
            for D in product(*(Ds[j] for j in lens)):
                U=G=0
                for d in D:U|=d;G|=hazard[d]
                if U&1 and connected(U):
                    w=Q((-1)**(r-1),r*freq[U])
                    j=sum(deg[d] for d in D)
                    a[k,j,freq[G]]+=w
                    wrong[k,j,sum(freq[hazard[d]] for d in D)]+=w
    return a,wrong

def high(a,x,u,k):
    return sum(c*x**j*(1-u)**g for (n,j,g),c in a.items() if n==k)
def weight(u,i):return u**i*(1-u)**(8-i)
def check():
    m=len(pattern)
    C=sum(17**j for j in range(m))
    u=Q(1,120*C)
    x=Q(2,5)
    small=Q(4,5)
    def shift(t):return t*(1+(1-t)/4)
    signed=Q()
    q0=Q()
    changes=[]
    for j in range(1<<m):
        T=[e for k,e in enumerate(pattern) if (j>>k)&1]
        h=[touches(T,D) for D in states]
        a,wrong=rooted(h)
        wt=2**len(T)*(-1)**(m-len(T))
        for base in [x,small]:
            pt,_,_=fixed(h,base)
            y=shift(base)
            pl,ps,coeff=fixed(h,y)
            assert all(v>=pl for v in ps)
            av=sum(ps[S]*weight(u,freq[S]) for S in states)
            assert pl<=av
            if base==x:
                assert av<=pt
                signed+=wt*pt
            else:assert av<=pt+16*m*m*u
            for k in (1,2,3):
                # Compare all powers of u at each x, through the Bernstein denominator.
                for count in range(9):
                    from math import comb
                    lhs=sum(c*y**d*comb(8-g,count) for (n,d,g),c in a.items() if n==k)
                    assert lhs==coeff[k,count],(T,k,count,lhs,coeff[k,count])
            if base==x:
                changes.append(dict(mask=j,lower=str(pl),averaged=str(av),upper=str(pt),
                   term2=str(high(a,y,u,2)),wrong2=str(high(wrong,y,u,2))))
    w=[x**k for k in deg]
    q0=sum(w[s]*(-1)**sum(crossed(s,e) for e in pattern) for s in states)/sum(w)
    assert signed==q0
    assert all(d['term2']!=d['wrong2'] for d in changes[1:])
    return dict(nsites=8,nedge_labels=len(ed),ordered_pattern=pattern,selector=str(u),x=str(x),
      small_x=str(small),coeff_comparisons=len(changes)*2*3*9,probability_comparisons=len(changes)*2*256,
      exact_reconstructed=str(signed),direct_spin=str(q0),cases=changes)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    res=check()
    data=(json.dumps(res,indent=2)+'\n').encode()
    p=here/'Check203.json'
    if sys.argv[1:]==['--init']:
        with p.open('xb') as f:f.write(data)
    if p.read_bytes()!=data:raise ValueError('evidence mismatch')
    print('coefficients',res['coeff_comparisons'],'conditional probabilities',res['probability_comparisons'])
    print('direct spin',res['direct_spin'],'wrong when counting with repetitions',res['cases'][-1]['wrong2'])
