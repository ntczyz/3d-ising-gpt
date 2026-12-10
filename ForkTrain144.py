"""True three-chain fork transfer, at isotropic activity 1/3.
The spectral calculation is independently repeated in original Ising spin coordinates.
"""
from itertools import product
from pathlib import Path
import json
import sympy as sy

Q=sy.Rational
s=sy.sqrt(97); t=Q(1,3); z=sy.symbols('z')
red=lambda a:sy.expand(sy.radsimp(a)).collect(s)
rho=(44+4*s)/81; beta=[Q(4,27),(44-4*s)/81]
avec=[rho/2,Q(16,81),(44-4*s)/162]
X=sy.Matrix([[1,2*t,t*t],[t,1+t*t,t],[t*t,2*t,1]])
E=sy.diag(1,t*t,t*t)*X;O=sy.diag(t,t,t**3)*X
G=sy.diag(1,2,1)*X
def kernel(T,root):
    h=(T-root*sy.eye(T.rows)).nullspace()[0]
    pivot=next(v for v in reversed(list(h)) if v!=0)
    return h.applyfunc(lambda v:red(v/pivot))
def ip(v,h,G):return red((v.T*G*h)[0])
def original_spins():
    # Spin reversal pairs represented by center spin +1, with all four independent leaf states.
    states=[(1,x,y) for x,y in product((1,-1),repeat=2)]
    def hor(a):return (1+t*a[0]*a[1])*(1+t*a[0]*a[2])
    def element(a,b):
        return hor(b)*sy.prod(1+t*x*y for x,y in zip(a,b))/8
    def mat(sign):return sy.Matrix([[element(a,b)+sign*element(a,tuple(-q for q in b)) for b in states] for a in states])
    A=mat(1); B=mat(-1); G=sy.diag(*[hor(a) for a in states]);v=kernel(A,rho)
    # Orthogonal odd spectral projections (the leaf-antisymmetric mode has zero weight).
    odds=avec+[Q(8,27)]
    qs=[kernel(B,a) for a in odds]
    results=[]
    for e in beta:
        h=kernel(A,e)
        coeff=[red(ip(v,q,G)*ip(q,h,G)/ip(q,q,G)) for q in qs]
        assert coeff[-1]==0
        L=red(sum(c*(rho/(rho-a)+e/(e-a)) for a,c in zip(odds,coeff)))
        results.append(red(L**2/(ip(v,v,G)*ip(h,h,G))))
    return results

def run():
    v=kernel(E,rho); odds=[kernel(O,a) for a in avec]
    algebra=sy.QQ.algebraic_field(s)
    ring=sy.FractionField(algebra,[z]);Z=ring.gens[0]
    ez=lambda value:ring.convert(red(value))
    out=[]
    for p,e in enumerate(beta):
        b=red(e/rho);h=kernel(E,e)
        cs=[red(ip(v,q,G)*ip(q,h,G)/ip(q,q,G)) for q in odds]
        assert red(sum(cs))==0
        weighted=ring.zero
        for a,c in zip(avec,cs):
            aa=ez(a/rho);bb=ez(b)
            weighted+=ez(c)*(aa*Z/(1-aa*Z)+aa/(bb*Z-aa))
        value=red(weighted.numer.as_expr().subs(z,1)/weighted.denom.as_expr().subs(z,1))
        amp=red(value**2/(ip(v,v,G)*ip(h,h,G)))
        row={'b':str(b),'at_z_one':str(amp),'odd_overlaps':list(map(str,cs))}
        if p==1:
            poly=sy.Poly(weighted.numer.as_expr(),z,extension=s).monic().as_expr()/z
            quart=sy.Poly(sy.cancel(poly),z,extension=s)
            expected=z**4-(165+15*s)*z**3/8+(22345+2255*s)*z**2/144-(5665+575*s)*z/16+(11809+1199*s)/72
            assert sy.Poly(expected,z,extension=s)==quart
            shifted=sy.Poly(quart.as_expr().subs(z,z+40),z,extension=s)
            assert all((c.subs(s,10)>0 and c.subs(s,9)>0) for c in shifted.all_coeffs())
            assert amp==Q(110592,2357003)
            row['quartic_numerator_up_to_nonzero_factor']=str(expected)
            row['coefficients_after_shift_40']=list(map(str,shifted.all_coeffs()))
        out.append(row)
    raw=original_spins()
    assert all(red(a-sy.sympify(b['at_z_one']))==0 for a,b in zip(raw,out))
    data={'t':str(t),'even_roots':list(map(str,[rho]+beta)),'odd_roots':list(map(str,avec)),
          'moving_lines':out,'independent_unfolded_spin_projectors':list(map(str,raw))}
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    print([(r['b'],r['at_z_one']) for r in out])
if __name__=='__main__':run()
