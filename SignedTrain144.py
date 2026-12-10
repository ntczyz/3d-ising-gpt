"""Outward-rounded rational isolating/interval certificate for the signed train at t=109/500."""
from pathlib import Path
from fractions import Fraction as F
import json
import sympy as sy

grid=10**48
class I:
    def __init__(self,a,b=None):
        if isinstance(a,I):
            self.lo,self.hi=a.lo,a.hi
        else:
            a=F(a);b=a if b is None else F(b)
            assert a<=b
            self.lo=F((a*grid).__floor__(),grid)
            self.hi=F((b*grid).__ceil__(),grid)
    def __add__(self,other):
        x=I(other);return I(self.lo+x.lo,self.hi+x.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,other):return self+(-I(other))
    def __rsub__(self,other):return I(other)+(-self)
    def __mul__(self,other):
        x=I(other);v=[a*b for a in [self.lo,self.hi] for b in [x.lo,x.hi]]
        return I(min(v),max(v))
    __rmul__=__mul__
    def __truediv__(self,other):
        x=I(other);assert x.lo*x.hi>0
        return self*I(1/x.hi,1/x.lo)
    def __rtruediv__(self,other):return I(other)/self
    def absup(self):return max(abs(self.lo),abs(self.hi))
    def box(self):
        q=10**14
        return [str(F((self.lo*q).__floor__(),q)),str(F((self.hi*q).__ceil__(),q))]

def isolate(matrix):
    p=sy.Matrix(matrix).charpoly().as_poly()
    roots=p.intervals(eps=sy.Rational(1,grid))
    assert len(roots)==len(matrix) and all(count==1 for _,count in roots)
    return [I(F(a),F(b)) for (a,b),_ in roots]

def eigen(matrix,r):
    u,v=([I(x)-(r if i==j else 0) for j,x in enumerate(matrix[i])] for i in (0,1))
    return [u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3] for i in range(3)]

def rows(X,d):return [[a*x for x in row] for a,row in zip(d,X)]
def dot(u,v):return sum((a*b for a,b in zip(u,v)),I(0))
def poly(u,v):
    out=[I(0)]*(len(u)+len(v)-1)
    for i,a in enumerate(u):
        for j,b in enumerate(v):out[i+j]+=a*b
    return out

def cert(t):
    X=[[1,2*t,t*t],[t,1+t*t,t],[t*t,2*t,1]]
    E=rows(X,[1,t*t,t*t]);O=rows(X,[t,t,t**3]);G=rows(X,[1,2,1])
    ee,oo=isolate(E),isolate(O)
    rho=ee[-1]
    b=ee[0]/rho
    aa=[x/rho for x in oo]
    oneE=isolate([[1,t],[t**3,t*t]])
    oneO=isolate([[t,t*t],[t*t,t]])
    onec=oneE[0]/oneE[1];onea=[x/oneE[1] for x in oneO]
    assert 0<b.lo and b.hi<min(onec.lo,(ee[1]/rho).lo,1)
    assert 0<aa[0].lo and aa[0].hi<min(aa[1].lo,aa[2].lo,*[a.lo for a in onea],t)
    assert max(*(a.hi for a in aa+onea),t)<1
    def ip(u,v):return dot(u,[dot(row,v) for row in G])
    h,v=eigen(E,ee[0]),eigen(E,rho)
    qs=[eigen(O,r) for r in oo]
    assert all(ip(q,q).lo>0 for q in [h,v]+qs)
    w=ip(v,qs[0])*ip(v,qs[0])/(ip(v,v)*ip(qs[0],qs[0]))
    assert w.lo>0
    cs=[ip(v,q)*ip(q,h)/ip(q,q) for q in qs]
    # Completeness gives sum c=0, hence coefficients z^0 and z^6 vanish exactly.
    bounds=[I(0)]*7
    for i,(a,c) in enumerate(zip(aa,cs)):
        N=[c*a,-2*c*a*a,c*a*b]
        for j,d in enumerate(aa):
            if i!=j:N=poly(N,[-d,b+d*d,-d*b])
        bounds=[r+s for r,s in zip(bounds,N)]
    assert all(bounds[k].lo<=0<=bounds[k].hi for k in (0,6))
    N=[c/bounds[5] for c in bounds[1:5]]
    R0=1/aa[0];R1=R0/b
    fixed_max=max(R0.hi,max(a.hi for a in aa+onea+[I(t)])/b.lo)
    assert fixed_max<R1.lo
    for cutoff in [20,40,100,250,500,1000,2000,5000]:
        err=sum(c.absup()/cutoff**(4-i) for i,c in enumerate(N))
        if err<1 and cutoff<R1.lo:break
    else:raise ArithmeticError("No sufficient cutoff")
    return {'t':str(t),'minimum_even':b.box(),'single_leaf_even':onec.box(),
            'minimum_odd':aa[0].box(),'endpoint_weight':w.box(),
            'outer_initial_R0':R0.box(),'outer_first_R1':R1.box(),
            'monic_quartic_ascending_excluding_leading': [q.box() for q in N],
            'positive_from':cutoff,'max_relative_lower_powers_at_cutoff':I(err).box()}

if __name__=='__main__':
    out=[cert(F(1,3)),cert(F(109,500))]
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(out,indent=2))
