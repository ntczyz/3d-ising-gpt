"""Four uses of a true transverse bridge joining two identical two-leaf caps.
At t=109/500 all entries live in QQ[rho], where rho is the positive Perron
root of a cubic. An independent characteristic determinant extracts the same
coefficients without the projected resolvent expansion.
"""
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import json
import sympy as sy
from sympy import QQ
from sympy.polys.matrices import DomainMatrix as DM

t=QQ(109,500)
x=sy.Symbol('r')
D=[QQ.one,t*t,t*t]
Dodd=[t,t,t**3]
X=[[1,2*t,t**2],[t,1+t*t,t],[t*t,2*t,1]]
A=[[D[i]*v for v in row] for i,row in enumerate(X)]
B=[[Dodd[i]*v for v in row] for i,row in enumerate(X)]
p=sy.Poly(sy.Matrix(A).charpoly(x).as_expr(),x,domain=QQ)
assert p.is_irreducible
F=QQ.alg_field_from_poly(p,alias='rho')
r=F.unit; lam=r*r
def matrix(data):
    return DM([[v if isinstance(v,type(r)) else F.convert(v) for v in row] for row in data],(len(data),len(data[0])),F)
pairs=list(combinations_with_replacement(range(3),2))
def fold(A):
    return [[A[i][a]*A[j][b]+(A[i][b]*A[j][a] if a!=b else 0) for a,b in pairs] for i,j in pairs]
EA,OB=fold(A),fold(B)
E=matrix(EA).mul(lam**-1); O=matrix(OB).mul(lam**-1)
I=DM.eye(6,F).to_dense()
v0=[F.one]+((matrix([[r,0],[0,r]])-matrix([row[1:] for row in A[1:]])).inv()*matrix([[row[0]] for row in A[1:]])).to_list_flat()
assert matrix(A)*matrix([[v] for v in v0])==matrix([[r*v] for v in v0])
v=matrix([[v0[i]*v0[j]] for i,j in pairs])
l=matrix([[((1 if i==j else 2)*comb(2,i)*comb(2,j))*v0[i]*v0[j]/(D[i]*D[j]) for i,j in pairs]])
one=lambda z:z.to_list()[0][0]
l=l.mul(one(l*v)**-1)
assert E*v==v and l*E==l and one(l*v)==F.one
P=v*l
res=(I-O).inv()
H=res*O
even=(I-E+P).inv()-P
s=one(l*H*v)
d=one(l*res*H*v)
delta=one(l*H*even*E*H*v)
variance=d-s-s*s
minor=one(l*O*O*v)-one(l*O*v)**2
h4=delta-s*d-s*s/2

def interpolation_check():
    # Full two-cap parity transfer. The y=x_bridge² degree is at most 6,
    # since a permutation must cross the two six-dimensional blocks equally.
    L=sy.Symbol('L')
    vecs=[]
    for bridge in range(7):
        EA0,OB0=sy.Matrix(EA),sy.Matrix(OB)
        raw=EA0.row_join(bridge*EA0).col_join((bridge*OB0).row_join(OB0))
        vecs.append(raw.charpoly(L).all_coeffs())
    Y=sy.Matrix([[(i*i)**j for j in range(7)] for i in range(7)])
    coeff=Y.inv()*sy.Matrix(vecs)
    pol=[sy.Poly.from_list(list(coeff.row(i)),L,domain=QQ) for i in range(3)]
    def ev(q):
        a=F.zero
        for c in q.all_coeffs():a=a*lam+F.convert(c)
        return a
    assert ev(pol[0])==F.zero
    first=-ev(pol[1])/ev(pol[0].diff())
    second=-(ev(pol[2])+ev(pol[1].diff())*first+ev(pol[0].diff().diff())*first**2/2)/ev(pol[0].diff())
    assert first/lam==s and second/lam-s**2/2==h4
    return [[str(v) for v in g.all_coeffs()] for g in pol]

def coefficient_array(a):
    return list(reversed(a.rep))+[QQ.zero]*(3-len(a.rep))

def float_bounds(a,lo,hi):
    coeffs=coefficient_array(a)
    return (sum(c*(lo if c>=0 else hi)**i for i,c in enumerate(coeffs)),
            sum(c*(hi if c>=0 else lo)**i for i,c in enumerate(coeffs)))

def decimal_bounds(a,b,n=16):
    k=10**n
    def fmt(i):
        return ('-' if i<0 else '')+f'{abs(i)//k}.{abs(i)%k:0{n}d}'
    return [fmt(int(a*k//1)),fmt(int(-(-b*k//1)))]

def run():
    pols=interpolation_check()
    lo,hi=QQ(1),1+QQ(1,100)
    def at(c):return QQ.convert(p.eval(c))
    assert at(lo)<0<at(hi)
    # Symmetric cap eigenproblem; off-vacuum row-sum bound <1.
    assert max(sum(row) for row in A[1:])<1 and sum(A[0])>1
    for _ in range(220):
        mid=(lo+hi)/2
        if at(mid)<0:lo=mid
        else:hi=mid
    vals={'s':s,'d':d,'pair_hankel_minor':minor,'odd_variance':variance,
          'even_feedback':delta,'two_point_part':-s*d-s*s/2,'fourth':h4}
    out={'t':str(t),'p_ascending':list(map(str,reversed(p.all_coeffs()))),
         'rho_interval':[str(lo),str(hi)],'p_full':pols,'values':{}}
    for k,a in vals.items():
        lower,upper=float_bounds(a,lo,hi)
        assert upper-lower<QQ(1,10**30)
        z=decimal_bounds(lower,upper)
        out['values'][k]={'polynomial_ascending':list(map(str,coefficient_array(a))),
                          'certified_interval':z}
        print(k,*z)
    assert float_bounds(delta,lo,hi)[0]>QQ(3189,10**8)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
if __name__=='__main__':run()
