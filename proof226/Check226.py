"""Direct finite-spin check for (2Z-periodic)^3 with three positive edges per site.
All actual comparisons are rational. Floats only format the log.
"""
from fractions import Fraction as Q
from itertools import product

def half_log(q,runs=80):
    q=Q(q)
    assert q>=1
    u=(q-1)/(q+1)
    v=sum(u**(2*i+1)/(2*i+1) for i in range(runs))
    return v,v+u**(2*runs+1)/((2*runs+1)*(1-u*u))

states=[]
for s in product((-1,1),repeat=8):
    same=sum(s[i]==s[i^(1<<k)] for i in range(8) for k in range(3))
    plus=s.count(1)
    y=[sum(si*(-1 if (i&p).bit_count()%2 else 1) for i,si in enumerate(s)) for p in range(8)]
    states.append((same,plus,y,s[0]*s[1]))

def exact(w,z):
    w,z=Q(w),Q(z)
    weights=[w**a*z**b for a,b,_,_ in states]
    Z=sum(weights)
    assert sum(q*z**(8-2*b) for q,(_,b,_,_) in zip(weights,states))==Z
    def avg(f):return sum(q*f(y,e) for q,(_,_,y,e) in zip(weights,states))/Z
    m=avg(lambda y,e:y[0])/8
    U=avg(lambda y,e:e)
    C=[(avg(lambda y,e:y[p]**2)-avg(lambda y,e:y[p])**2)/8 for p in range(8)]
    assert sum(C)/8==1-m*m
    assert sum(t*4*p.bit_count() for p,t in enumerate(C))/8==6*(1-U)
    return m,U,C

def audit():
    largest=Q(0)
    counter=0
    for w in [1,Q(3,2),2,3,5]:
        K=half_log(w)[1]
        old=None
        for z in [Q(1001,1000),Q(21,20),Q(6,5),2,4]:
            hl,hh=half_log(z)
            m,u,c=exact(w,z)
            assert m>0
            assert hl/m>=4*(Q(1,5)-half_log(w)[0])
            for p,t in enumerate(c):
                value=(K*(4*p.bit_count())+hh/m)*t
                assert 0<=value<=1, (w,z,p,float(value))
                largest=max(largest,value)
                counter+=1
                if old:
                    assert t<=old[p]
            old=c
    print("integer spin states",len(states),"certified mode tests",counter,
          "largest massive ratio, rounded",round(float(largest),12))
    a,e,t=exact(3,Q(1001,1000)); b,u,s=exact(3,2)
    delta=b*b-a*a
    d=u-e
    assert d>0 and 2*delta**3>5*d
    assert sum(v-w for v,w in zip(t,s))/8==delta
    assert sum((v-w)*4*p.bit_count() for p,(v,w) in enumerate(zip(t,s)))/8==6*d
    print("finite positive fields, w=3, z from 1001/1000 to 2",
          "m0,m1,Delta,d,2*Delta^3/(5*d)",*[round(float(v),10) for v in (a,b,delta,d,2*delta**3/(5*d))])
    print("mass of constant-frequency difference",round(float((t[0]-s[0])/8),10))
    print("Thermodynamic limit is required before replacing the low-frequency sum by the ball integral.")
if __name__=='__main__':
    audit()
