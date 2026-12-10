"""All edge multiplicities on an embedded double fork, certified by integer Collatz bounds."""
from functools import cache
from fractions import Fraction as F
from pathlib import Path
import json
import mpmath as mp

P,Q=109,500
BUDGET=1<<200


@cache
def root_interval(length,left,right):
    # A side with a single continuation is just an extra step of the spine.
    if left==1 or right==1:
        return root_interval(length+int(left==1)+int(right==1),
                             0 if left==1 else left,0 if right==1 else right)
    if left>right:
        return root_interval(length,right,left)
    ends=[(i,i+1) for i in range(length)]
    for tip,number in ((0,left),(length,right)):
        for _ in range(number):
            ends.append((tip,len(ends)+1))
    m=len(ends)
    n=m+1
    max_even=n//2*2
    boundaries=[0]
    for a,b in ends:
        edge=(1<<a)|(1<<b)
        boundaries += [old^edge for old in boundaries]
    lookup=[P**j*Q**(max_even-j) for j in range(max_even+1)]
    diagonal=[lookup[s.bit_count()] for s in boundaries]
    divisor=Q**(m+max_even)
    def apply(vector):
        v=vector[:]
        for bit in range(m):
            k=1<<bit
            for start in range(0,len(v),2*k):
                for i in range(start,start+k):
                    a,b=v[i],v[i+k]
                    v[i]=Q*a+P*b
                    v[i+k]=P*a+Q*b
        return [x*d for x,d in zip(v,diagonal)]
    z=[BUDGET]*len(diagonal)
    for count in range(100):
        w=apply(z)
        if count>=15 and count%5==0:
            lo=hi=0
            for i in range(1,len(w)):
                if w[i]*z[lo]<w[lo]*z[i]: lo=i
                if w[i]*z[hi]>w[hi]*z[i]: hi=i
            lower=F(w[lo],divisor*z[lo])
            upper=F(w[hi],divisor*z[hi])
            if upper-lower<F(1,10**28):
                return lower,upper
        z=[max(1,a*BUDGET//w[0]) for a in w]
    raise RuntimeError(f"Collatz certificate did not close for {length,left,right}")


def fmt(q):
    return mp.nstr(mp.mpf(q.numerator)/q.denominator,24)


def main():
    mp.mp.dps=65
    multiplicities=json.loads(Path(__file__).with_name('Corridor143.json').read_text())['embeddings']
    out=[]
    # Exponentiate the signed 2nd differences before taking a logarithm.
    cumulative_lower=cumulative_upper=F(0)
    for L in range(1,11):
        a=b=F(1)
        for p,q,co in ((0,0,1),(0,1,-4),(0,2,2),(1,1,4),(1,2,-4),(2,2,1)):
            low,high=root_interval(L,p,q)
            a*=(low if co>0 else high)**co
            b*=(high if co>0 else low)**co
        assert 1<a<=b
        # (x-1)/x <= log(x) <= x-1, both rigorous for x >= 1.
        lo=(a-1)/a
        hi=b-1
        # For reporting the much tighter central estimate use high-precision log.
        mid=mp.log(mp.mpf(a.numerator)/a.denominator)
        cumulative_lower+=multiplicities[L-1]*lo
        cumulative_upper+=multiplicities[L-1]*hi
        out.append(dict(length=L,embeddings=multiplicities[L-1],weight=mp.nstr(mid,20),
                        positive=True,lower_display=fmt(lo),upper_display=fmt(hi)))
        print(L,out[-1]['weight'],flush=True)
    target=Path(__file__).with_suffix('.json')
    # Exact outward rounding for the aggregate, in units of 10^(-21).
    scale=10**21
    target.write_text(json.dumps(dict(rows=out,scale=scale,
        aggregate_lower_integer=int(cumulative_lower*scale),
        aggregate_upper_integer=-int((-cumulative_upper*scale)//1)),indent=2)+'\n')


if __name__=='__main__':
    main()
