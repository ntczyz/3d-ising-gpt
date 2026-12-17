"""Independent executable checks for the finite encodings and the endpoint rule."""
from itertools import product
from fractions import Fraction as Q
from Solver217 import (
    B,C,add,axes,box,contract,origin,stage,shape,grid,choose_radius,polynomial,
    required,bounds,passes
)


def enumerate_spins(V,v,plus,A,signs,S):
    V=sorted(V)
    z=f=h=Q(0)
    for spins in product((1,-1),repeat=len(V)):
        D={x for x,t in zip(V,spins) if t==-1}
        m=sum((add(x,a) not in D) and (plus or add(x,a) in V) for x in D for a in axes)
        w=v**m
        z+=w
        f+=w*((-1)**len(D&A) if signs is None else
              all((x in D)==(s==-1) for x,s in signs.items()))
        h+=w*(len(S)-2*len(S&D))**2
    return f/z,h/z


def main():
    small=set(product(range(2),repeat=3))|{(4,1,0)}
    A={(4,1,0),(1,1,1),(0,0,0)}
    S={(0,0,0),(1,1,0),(1,0,0),(0,1,0)}
    for plus in (False,True):
        for signs in (None,{x:(-1 if x==origin else 1) for x in A}):
            for v in (Q(0),Q(2,7),Q(1)):
                assert contract(small,v,plus,A,signs,S)==enumerate_spins(small,v,plus,A,signs,S)
    print('12 direct checks passed including disconnected pieces, moments and endpoints')
    # Compare fixed-v elimination against an entire independently packed polynomial.
    for v in (Q(1,8),Q(4,9),Q(1)):
        assert stage([origin],1,v)==polynomial(3,True,v)
    free=set(product(range(4),repeat=3))
    middle={(1,1,1),(1,1,2)}
    assert contract(free,Q(1,4),False,middle)[0]==polynomial(4,False,Q(1,4))
    print('3^3 plus and 4^3 free integer contractions match both full coefficient lists')
    # The 2-site window has 36 sites with both spins strictly inside.
    pair={origin,(1,0,0)}
    v=Q(1,8)
    eps=Q(1,40)
    n=choose_radius(eps,k=2,v=v,last=1)
    assert n==1
    U,L=bounds(n,v)
    assert passes(U,L,eps/2)
    F=stage(pair,n,v)
    probs=[stage(pair,n,v,{origin:a,(1,0,0):b}) for a,b in product((1,-1),repeat=2)]
    assert sum(probs)==1 and F==probs[0]+probs[3]-probs[1]-probs[2]
    print("v=1/8, n=1, k=2 certified absolute error <=",eps)
    print("finite <sigma_0 sigma_e1>",F)
    print("finite ++,+-,-+,--",*probs)
    print("unclipped two-point enclosure",max(Q(0),F-eps),min(Q(1),F+eps))
    assert choose_radius(Q(1,4),k=1,v=Q(16,25),last=1) is None
    assert grid(1,Q(99,100),256)
    assert not grid(1,Q(9,10),256)
    print("radius 1, 256 equal v intervals: delta=.99 pass, delta=.90 not certified")
    assert 0 < required(Q(1,2)) <= Q(1,8*B) and B > 1+2*C
    assert len(shape(pair,1))==36
    print("all tests passed")


if __name__=='__main__':
    main()
