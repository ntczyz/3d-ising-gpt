"""Finite-field check of the degree of the infinite-depth *scalar*, not just the root."""
from TubeAlgebra20 import data
import sympy as sp
x=sp.symbols('x')
prime=109
def poly(seq):
    return sp.Poly.from_list(list(seq),x,modulus=prime)
def asc(f):
    return [int(f.nth(i))%prime for i in range(14)]
def certificate():
    A,C,_=data(sp.Rational(25,16))
    A=(16**13*A).applyfunc(int)
    cap0=4*16**6*C
    assert all(v.is_integer for v in cap0)
    cap=cap0.applyfunc(int)
    P=A.charpoly().as_poly()
    f=poly(P.all_coeffs())
    assert f.degree()==14 and f.is_irreducible
    row=sp.eye(14)[0,:]
    powers=[row]
    for c in P.all_coeffs()[1:-1]:
        powers.append((powers[-1]*A+c*row).applyfunc(lambda v:v%prime))
    caps=sp.Matrix.vstack(*powers)*cap
    w,Q,a,b,c,d,e,g=[poly(caps[:,i]) for i in range(8)]
    num=9*(Q*w-a*b-c*d+e*g)
    den=w*(41*w+9*d)
    val=(num*sp.invert(den,f))%f
    def power(v,n):
        u=poly([1])
        while n:
            if n%2: u=(u*v)%f
            v=(v*v)%f
            n//=2
        return u
    assert power(val,prime**7)!=val and power(val,prime**2)!=val
    print('P in ascending order',asc(f)+[1])
    print('correction in F109[z]/P',asc(val))
    print('adjugate caps in descending order, mod109',[list(map(lambda v:int(v)%prime,caps[:,i])) for i in range(8)])
    return f,val
if __name__=='__main__': certificate()
