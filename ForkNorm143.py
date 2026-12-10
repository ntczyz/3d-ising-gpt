"""Rigorous all-rational bounds for the infinite fork norm, with no root isolation."""
from fractions import Fraction as F
from pathlib import Path
import json

t=F(109,500)
N=20
M=16
Q=10**16

def cap(k):
    size=2**k
    def diag(i,p):
        h=i.bit_count()
        return t**(h+(h+p)%2)
    return ([diag(i,0) for i in range(size)],
            [[diag(i,0)*t**((i^j).bit_count()) for j in range(size)] for i in range(size)],
            [[diag(i,1)*t**((i^j).bit_count()) for j in range(size)] for i in range(size)])

def mult(T,v):return [sum(x*y for x,y in zip(row,v)) for row in T]

def endpoints(k):
    D,E,O=cap(k);s=len(D)
    columns=[[int(i==j) for i in range(s)] for j in range(s)]
    for _ in range(M): columns=[mult(E,col) for col in columns]
    lo=[];hi=[]
    for i in range(s):
        ratios=[col[i]/col[0] for col in columns]
        a=min(ratios)*Q;b=max(ratios)*Q
        lo.append(F(a.numerator//a.denominator,Q))
        hi.append(F(-((-b.numerator)//b.denominator),Q))
    assert lo[0]==hi[0]==1 and max(hi)<=1
    assert all(x>0 for x in lo)
    return lo,hi

def prod_bound(k):
    lo,hi=endpoints(k);D,E,O=cap(k)
    normL=sum(lo[i]**2/d for i,d in enumerate(D));normH=sum(hi[i]**2/d for i,d in enumerate(D))
    eigL=mult(E,lo)[0];eigH=mult(E,hi)[0]
    assert eigL>=1
    a,b=lo,hi
    arr=[]
    for n in range(1,N+1):
        a,b=mult(O,a),mult(O,b)
        lower=sum(lo[i]*y/d for i,(y,d) in enumerate(zip(a,D)))/(normH*eigH**n)
        upper=sum(hi[i]*y/d for i,(y,d) in enumerate(zip(b,D)))/(normL*eigL**n)
        assert 0<=lower<=upper
        arr.append((lower,upper))
    assert max(sum(row) for row in O)<=t*(1+t)**2
    assert sum(hi[i]/d for i,d in enumerate(D))<=2
    return arr

def outward(x,digits=20):
    z=10**digits; n=(x*z).numerator//(x*z).denominator
    return [f'{n//z}.{n%z:0{digits}d}',f'{(n+1)//z}.{(n+1)%z:0{digits}d}']

def cert():
    a,b,c=map(prod_bound,range(3));out=[]
    for ((a0,a1),(b0,b1),(c0,c1)) in zip(a,b,c):
        lo=c0-2*b1+a0;hi=c1-2*b0+a1
        out.append((max(lo,-hi,0)**2,max(abs(hi),abs(lo))**2))
    lower=sum(z[0] for z in out);finite=sum(z[1] for z in out)
    q=t*(1+t)**2
    tail=8**2*q**(2*N+2)/(1-q*q)
    assert F(145,10**9)<lower<=finite<finite+tail<F(146,10**9)
    gamma=3*t**2*((1+t)/(1-t))**2
    corridor=18*t**2*(finite+tail)*gamma**12/(1-gamma)
    assert corridor<F(57,10**14)
    result={'t':str(t),'matrix_power_for_Perron_ratio':M,'truncation':N,
            'eigenvector_brackets_in_units_1e-16':[[[int(x*Q) for x in l] for l in endpoints(k)] for k in range(3)],
            'finite_lower':outward(lower),'finite_upper':outward(finite),'tail_upper':outward(tail),
            'infinite_upper':outward(finite+tail),'gamma':str(gamma),'corridor_upper':outward(corridor,23)}
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,indent=1))
    return result
if __name__=='__main__':cert()
