"""Exact arbitrary-temperature specification of the infinite-height 3x2 correction."""
from TubeMemory20 import HORIZONTAL, TOP, TOP_EDGES, SOURCES, unequal
import sympy as sp

def canon(s):
    return min(s,63-s)
def orbit(s):
    def reflected(fx,fy):
        v=0
        for i in range(6):
            x,y=i%3,i//3
            j=(2-x if fx else x)+3*(1-y if fy else y)
            v|=((s>>i)&1)<<j
        return canon(v)
    return tuple(sorted({reflected(fx,fy) for fx in (0,1) for fy in (0,1)}))

def data(q):
    orbits=sorted({orbit(s) for s in range(32)})
    weight=lambda s:q**(7-sum(unequal(s,i,j) for i,j in HORIZONTAL))
    matrix=sp.Matrix([[sum(weight(v)*(q**(6-(s^v).bit_count())+q**((s^v).bit_count())) for v in group)
                      for group in orbits] for (s,*_) in orbits])
    def top(s,src):
        return sum((-1)**sum((v>>i)&1 for i in src)*q**(6-
              sum(unequal(v,i,j) for i,j in TOP_EDGES)-
              sum(((s>>u)^(v>>i))&1 for i,u in enumerate(TOP))) for v in range(16))
    caps=sp.Matrix([[sum(top(s,src) for s in group)/sp.Integer(len(group)) for src in SOURCES] for group in orbits])
    return matrix,caps,orbits

if __name__=='__main__':
    q=sp.Rational(25,16)
    A,C,groups=data(q)
    P=A.charpoly().as_poly()
    print('orbits/dimensions',len(groups),[len(g) for g in groups])
    print('characteristic factor degrees at 25/16',[(f.degree(),p) for f,p in P.factor_list()[1]])
    # adjugate row via the polynomial matrix coefficients of (z I-A)^(-1).
    # Isolate the Perron root exactly before evaluating at the interval midpoint.

    roots=sp.polys.polytools.intervals(P,eps=sp.Rational(1,10**74))
    (l,u),_=roots[-1]
    z=(l+u)/2
    row=sp.eye(A.rows)[0,:]
    power=row
    adjrow=row
    for c in P.all_coeffs()[1:-1]:
        power=power*A+c*row
        adjrow=z*adjrow+power

    caps=adjrow*C
    m=[v/caps[0] for v in caps]
    _,Q,a,b,c,d,e,f=m
    t=(q-1)/(q+1)
    value=t*(Q-a*b-c*d+e*f)/(1+t*d)
    print('infinite correction (diagnostic decimal)',sp.N(value,32))

