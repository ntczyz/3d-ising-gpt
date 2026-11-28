from Channel52 import symmetric_power
from sympy import Matrix,eye,symbols,Poly,factor,QQ, factor_list,primerange
from fractions import Fraction

def matrices(h,y):
    site=lambda d:Matrix([[1,1],[d*y,d]])
    return symmetric_power(site(h*h)),h*h*symmetric_power(site(h))
def paired_poly(h,y,y0):
    A,B=matrices(h,y)
    M=A.row_join(A).col_join((y0*B).row_join(B))
    t=symbols('t'); p=M.charpoly(t).as_poly()
    c=(1-y0)*h**8*(1-y)**4
    g=Poly(0,t); rem=p
    for k in range(5,-1,-1):
        val=rem.nth(5+k)
        g+=Poly(val*t**k,t)
        rem-=Poly(val*t**(5-k)*(t*t+c)**k,t)
    assert rem.is_zero
    return g,c,A,B,p
def cycles(g):
    g=g.clear_denoms(convert=True)[1].primitive()[1]
    found={}
    for p in primerange(3,350):
        if int(g.LC())%p==0: continue
        f=g.set_modulus(p)
        if f.gcd(f.diff()).degree()>0:continue
        parts=tuple(sorted(k.degree() for k,e in f.factor_list()[1]))
        if parts in ((5,),(2,3),(1,1,1,2)) and parts not in found:
            found[parts]=(p,[int(v)%p for v in g.all_coeffs()])
    return found
if __name__=='__main__':
    from sympy import Rational as R
    g,c,A,B,p=paired_poly(R(1,4),R(1,4),R(1,4))
    print('polynomial',g.clear_denoms(convert=True)[1].primitive()[1].as_expr())
    print(cycles(g))
