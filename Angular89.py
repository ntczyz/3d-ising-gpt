"""Reduce moments <b^j/(1-w*s²)> to the basis 1, P(w), P'(w)."""
from functools import lru_cache
from math import comb
from sympy import cancel, symbols

w,P,Q=symbols('w P Q')


def central(k):
    return comb(2*k,k)


@lru_cache(None)
def one_axis(n):
    if n==0:
        return P
    if n==1:
        return 4*P-(1-16*w)*Q/2
    return cancel(((n-1)*(1+16*w)*one_axis(n-1)-2*(2*n-3)*one_axis(n-2))/
                  (2*w*(2*n-1)))


def powers(j):
    # Multinomial expansion of (U+V-4)^j.
    for a in range(j+1):
        for b in range(j-a+1):
            yield a,b,comb(j,a)*comb(j-a,b)*(-4)**(j-a-b)


def reduce_moment(j):
    result=0
    for a,b,c in powers(j):
        m,n=min(a,b),abs(a-b)
        polynomial=sum(w**i*central(n+i)*central(i) for i in range(m))
        result+=c*(one_axis(n)-polynomial)/w**m
    return cancel(result)


def coefficients(j,length):
    return [sum(c*central(k+a)*central(k+b) for a,b,c in powers(j))
            for k in range(length)]


if __name__=='__main__':
    for j in range(13):
        reduced=reduce_moment(j)
        # Clear the possible pole at w=0 before comparing exact polynomials.
        numerator,denominator=reduced.as_numer_denom()
        length=14
        prec=length+denominator.as_poly(w).degree()+2
        p=sum(central(k)**2*w**k for k in range(prec))
        direct=sum(c*w**k for k,c in enumerate(coefficients(j,prec)))
        check=(numerator.subs({P:p,Q:p.diff(w)})-denominator*direct).expand()
        assert all(check.coeff(w,k)==0 for k in range(prec-1))
        # Independent expansion of (1+4c)^-1 P((a²+c)/(1+4c)^2).
        for k,v in enumerate(coefficients(j,length)):
            mixed=sum(central(k+r)**2*comb(k+r,k)*(-4)**(j-r)*comb(2*k+j+r,j-r)
                      for r in range(j+1))
            assert mixed==comb(2*k+j,j)*v
        if j<=2: print(j,reduced)
