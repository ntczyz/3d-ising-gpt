"""Perron-vector obstruction to homogeneous nearest-neighbor XY on real star strips."""
from fractions import Fraction as F
from itertools import permutations
from math import comb
from pathlib import Path
import json
import sympy as sy

def prod(a):
    out=1
    for b in a:out*=b
    return out
def sig(p):return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
def orbit(k,t):
    return [[sum(comb(i,h)*comb(k-i,j-h)*t**(i+j-2*h) for h in range(max(0,j-k+i),min(i,j)+1))
             for j in range(k+1)] for i in range(k+1)]
def halfD(k,t):
    X=orbit(k,t); d=[t**((i+i%2)//2) for i in range(k+1)]
    return [[d[i]*d[j]*X[i][j] for j in range(k+1)] for i in range(k+1)]
def mul(A,v):return [sum(a*b for a,b in zip(row,v)) for row in A]
def cut(x,y):
    n=10**28;return F((x*n).__floor__(),n),F((y*n).__ceil__(),n)
def perron(k,tl,tu):
    mats=[halfD(k,tl),halfD(k,tu)];power=[]
    for A in mats:
        cols=[[int(i==j) for i in range(k+1)] for j in range(k+1)]
        for _ in range(18):cols=[mul(A,c) for c in cols]
        power.append(cols)
    l,h=power
    return [cut(min(l[j][i]/h[j][0] for j in range(k+1)),max(h[j][i]/l[j][0] for j in range(k+1)))
            if i else (F(1),F(1)) for i in range(k+1)]
def halfActivity(t):
    l,h=F(0),F(1)
    for _ in range(95):
        m=(l+h)/2
        if 2*m<t*(1+m*m):l=m
        else:h=m
    return cut(l,h)
def other(k,tl,tu,v):
    xl,_=halfActivity(tl);_,xu=halfActivity(tu)
    lo=mul(orbit(k,xl),[tl**((i+i%2)//2)*v[i][0] for i in range(k+1)])
    hi=mul(orbit(k,xu),[tu**((i+i%2)//2)*v[i][1] for i in range(k+1)])
    return [cut(l/hi[0],h/lo[0]) if i else (F(1),F(1)) for i,(l,h) in enumerate(zip(lo,hi))]
def add(A,B):return A[0]+B[0],A[1]+B[1]
def scale(k,a):return (k*a[0],k*a[1]) if k>=0 else(k*a[1],k*a[0])
def mulI(a,b):return min(i*j for i in a for j in b),max(i*j for i in a for j in b)
def minor(k,v):
    mat=[]
    for i in range(4):
        l=scale(i,v[i-1]) if i else (0,0); h=scale(k-i,v[i+1]) if i<k else (0,0)
        mat.append([v[i],scale(k+1-2*(i+i%2),v[i]),add(l,h),scale((-1)**i,add(l,scale(-1,h)))])
    total=(0,0)
    for pi in permutations(range(4)):
        a=(1,1)
        for i,j in enumerate(pi):a=mulI(a,mat[i][j])
        total=add(total,scale(sig(pi),a))
    return total
def symbolic():
    t,r=sy.symbols('t r')
    H=r*sy.eye(4)-sy.Matrix(halfD(3,t))
    P=sy.Poly(H.det(method='domain-ge'),r,domain=sy.ZZ.poly_ring(t))
    v=[(-1)**i*H[1:,[j for j in range(4) if j!=i]].det(method='domain-ge') for i in range(4)]
    a,b,c,d=v
    D=-16*(2*a*a*b*d-3*a*b*b*c+3*a*c**3-2*a*c*d*d-3*b**3*d+3*b*c*c*d)
    raw=sy.Poly(D,r,domain=P.domain);quot,rem=raw.div(P)
    content=16*t**7*(t**2-1)
    reduced=sy.Poly(sy.cancel(rem.as_expr()/content),r,domain=P.domain)
    assert raw==quot*P+content*reduced
    R=sy.factor(P.resultant(reduced))
    K=3*t**6+5*t**4+5*t**2-1
    expected=729*t**86*(t**2-1)**36*K**2*(t**6+4*t**4+9*t**2+2)**4*(49*t**10+100*t**8+78*t**6+4*t**4+9*t**2+16)
    assert sy.expand(R-expected)==0
    # In QQ[t]/K prove common eigenvalue factor and discriminate which root is Perron.
    dom=sy.QQ.alg_field_from_poly(sy.Poly(K,t),alias='t')
    def compose(poly):
        cs=[]
        for a in poly.all_coeffs():
            val=dom.zero
            for c in sy.Poly(a,t).all_coeffs():val=val*dom.unit+dom.convert(c)
            cs.append(val)
        return sy.polys.polyclasses.DMP.from_list(cs,0,dom)
    g=compose(P).gcd(compose(reduced))
    gform=sy.Poly(r*r-(1+5*t**4)*r+(218*t**4+452*t*t-82)/27,r,domain=sy.QQ.poly_ring(t))
    assert compose(gform)==g
    return {'characteristic':str(P.as_expr()),'cofactor_coordinates':list(map(str,v)),
            'primitive_resultant':str(R),'gcd_at_exception':str(gform.as_expr())}
def main():
    e0,e1=F(410695654,10**9),F(410695655,10**9)
    f=lambda t:3*t**6+5*t**4+5*t**2-1
    assert f(e0)<0<f(e1)
    data={'all_t':symbolic(),'finite':{}}
    # The exceptional gcd's larger root lies above one. The lower 3x3
    # principal block has row sum <1 so Schur's equation for r>1 is unique.
    assert max(sum(row[1:]) for row in halfD(3,e1)[1:])<F(41,100)
    assert -5*e0**4+(218*e1**4+452*e1**2-82)/27<0
    a,b,c,d=perron(3,e0,e1)
    det3=scale(-4,mulI(a,add(add(scale(2,mulI(b,b)),mulI(b,d)),add(scale(-1,mulI(a,c)),scale(-2,mulI(c,c))))))
    assert F(187,1000)<det3[0]<=det3[1]<F(188,1000)
    data['exception_three_by_three_minor']=['187/1000','188/1000']
    for k,tl,tu in [(3,F(1,3),F(1,3)),(3,F(1,5),F(1,5)),(4,F(1,3),F(1,3)),(4,e0,e1)]:
        vec=perron(k,tl,tu)
        for name,v in [('halfD',vec),('halfX',other(k,tl,tu,vec))]:
            b,c=minor(k,v);assert b>0 or c<0
            z=10**12;l=(b*z).__floor__();h=(c*z).__ceil__()
            key=f'k{k}_{tl}_{tu}_{name}'
            data['finite'][key]=[str(F(l,z)),str(F(h,z))]
            print(key,float(F(l,z)),float(F(h,z)))
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
if __name__=='__main__':main()
