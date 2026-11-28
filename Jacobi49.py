"""Verify the path Jacobi parameters against independent subset/run coefficients."""
from fractions import Fraction as Q
from math import prod
from sympy import Matrix

def verify(h):
    a,u=[Q(1)],[Q(1)]
    for m in range(1,27):
        subsets=sum(a[i]*u[m-1-i] for i in range(m))
        dm=h**(m+1)
        u.append(subsets/(1-dm)); a.append(dm*u[-1])
    alpha=lambda n: h**(n+1)/(1-h**(2*n+1))-h**(n+2)/(1-h**(2*n+3))
    beta=lambda n: h**(4*n+2)*(1-h)**2/((1-h**(2*n))*(1-h**(2*n+1))**2*(1-h**(2*n+2)))
    row=[Q(1)]
    for n in range(25):
        assert row[0]*a[1]==a[n+1]
        row=[(row[i]*alpha(i) if i<len(row) else 0)+(row[i-1] if i else 0)
             +(row[i+1]*beta(i+1) if i+1<len(row) else 0) for i in range(len(row)+1)]
    for n in range(1,8):
        expected=a[1]**n*prod(beta(i)**(n-i) for i in range(1,n))
        assert expected==Matrix([[a[i+j+1] for i in range(n)] for j in range(n)]).det()>0
    print(h,'25 moments and 7 exact Hankel determinants passed')

if __name__=='__main__':
    for h in (Q(1,4),Q(625,1521)):
        verify(h)
