"""Exact checkerboard-column elimination, interval cross ratios and conditional odds."""
from fractions import Fraction as Q
from itertools import product
from math import prod

def segment(odds,tau):
    # Site weight of minus is 1, plus is odds=e^(2H). Constants cancel in cross ratios.
    minus=plus=Q(1,2)
    for o in odds:
        minus,plus=((1+tau)*minus+(1-tau)*plus)/2,o*((1-tau)*minus+(1+tau)*plus)/2
    return plus+minus

def check_intervals():
    tau=Q(1,3)
    fields=[Q(16),Q(1,4),Q(4),Q(1),Q(1,16),Q(4)]
    weight=Q(1)
    for d in range(len(fields)):
        for i in range(len(fields)-d):
            w=fields[i:i+d+1]
            u=segment(w,tau)
            if d:u=u*segment(w[1:-1],tau)/(segment(w[1:],tau)*segment(w[:-1],tau))
            weight*=u
            if d:assert (u>1)-(u<1)==((w[0]-1)*(w[-1]-1)>0)-((w[0]-1)*(w[-1]-1)<0)
    assert weight==segment(fields,tau)
    for d in range(1,21):
        w=[Q(16)]+[Q(1)]*(d-1)+[Q(16)]
        assert segment(w,tau)*segment(w[1:-1],tau)/(segment(w[1:],tau)*segment(w[:-1],tau))==1+Q(15,17)**2*tau**d

def check_box():
    # Open 2x2x3 cubic box. Nearest-neighbor edge weight 2 when spins agree, 1 otherwise.
    histories=list(product((-1,1),repeat=3))
    def edge(a,b):return 2 if a==b else 1
    def vert(a):return prod(edge(i,j) for i,j in zip(a,a[1:]))
    def horiz(a,b):return prod(edge(i,j) for i,j in zip(a,b))
    def raw(a,b):
        return sum(prod(map(vert,(a,b,u,v)))*horiz(a,u)*horiz(a,v)*horiz(b,u)*horiz(b,v)
                   for u,v in product(histories,repeat=2))
    def column(a,b):
        odds=[Q(2)**(i+j) for i,j in zip(a,b)]
        lows=prod(edge(-1,i)*edge(-1,j) for i,j in zip(a,b))
        return 2*3**(len(a)-1)*lows*segment(odds,Q(1,3))
    for a,b in product(histories,repeat=2):
        assert raw(a,b)==vert(a)*vert(b)*column(a,b)**2
    # Conditional odds for the middle spin of a; incoming cavity odds from either side.
    for lo,hi in product((-1,1),repeat=2):
        for b in histories:
            def incoming(s,r):
                o=Q(2)**(s+r)
                return (2*o+1)/(o+2)
            # Center field from b; unnormalized hidden weights with changing a.
            o=Q(2)**b[1]*incoming(lo,b[0])*incoming(hi,b[2])
            pred=Q(2)**(lo+hi)*((2*o+1)/(o+2))**2
            assert pred==Q(raw((lo,1,hi),b),raw((lo,-1,hi),b))
if __name__=='__main__':
    check_intervals();check_box()
    print('interval products, neutral gaps 1..20, all 64 projected box weights and 32 conditional odds verified')
