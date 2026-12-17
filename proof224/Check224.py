"""Finite checks and a counterexample to dropping the infinite-volume input."""
from fractions import Fraction as F
from itertools import product

# Cubic torus of side two, positive-axis edges counted at every site.
def data(w,z):
    X=[0]*4
    A=B=0
    for s in product((-1,1),repeat=8):
        same=sum(s[i]==s[i^(1<<j)] for i in range(8) for j in range(3))
        val=w**same*z**s.count(1)
        A+=val
        B+=s[0]*val
        for r in range(4):
            X[r]+=s[0]*s[(1<<r)-1]*val
    return F(B,A),[F(x,A) for x in X]

def direct():
    for w,z in [(2,2),(3,2),(5,3)]:
        zero,U=data(w,1)
        m,V=data(w,z)
        assert zero==0
        d=[a-b for a,b in zip(V,U)]
        # All coordinate reflections and permutations; distances squared 0,1,2,3.
        assert all(0<=x<=i*d[1] for i,x in enumerate(d))
        avg=(3*d[1]+3*d[2]+d[3])/8
        assert avg<=F(3,2)*d[1]
        # Zero-field finite block V2 has a macroscopic symmetric mode.
        v2=(1+3*U[1]+3*U[2]+U[3])/8
        assert m*m<=v2+avg
        print('w,z',w,z,'M %.10f'%m,'gains',*[f'{float(x):.9g}' for x in d[1:]],
              'zero-field V2 %.9g'%v2,'wrong finite ratio %.8g'%(2*m**6/(243*d[1])))
        if w>=3:assert 2*m**6>243*d[1]
    print('No substitution of zero finite magnetization for infinite spontaneous magnetization.')

def rounding():
    # Determine the sharpest constant in the one-variable optimization of
    # D <= 6/n+(n^2-1)d/2 at these rational D, not a spin simulation.
    best=0
    for i in range(1,1001):
        D=F(i,1000)
        n=int(9/D+F(1,2))
        val=D**3*(n*n-1)/(D-6/F(n))
        assert val<=243
        best=max(best,val)
    print('integer optimization, 1000 tests, largest 2D^3/d from selected n %.11f'%best)

def artificial():
    # A positive trigonometric covariance with atom at small p makes the
    # quadratic distance factor sharp in the abstract spectral step.
    from math import sin
    for j in (2,12,128):
        k=1e-5
        print('illustration |x|',j,'ratio %.10f'%((sin(j*k/2)/(j*sin(k/2)))**2))
if __name__=='__main__':
    direct()
    rounding()
    artificial()
