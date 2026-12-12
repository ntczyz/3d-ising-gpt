"""Finite-field certificates for ratios of positive corner eigenvalues."""
from Flip156 import corner
from hashlib import sha256
from sympy import Poly, Symbol, isprime
from sympy.polys.galoistools import gf_irreducible_p
from sympy.polys.domains import ZZ

x=Symbol("x")
# Same polynomial as Words157.residual.
residual=Poly(x**48-x**40-x**39-x**33+x**32-3*x**31-4*x**30-4*x**29-4*x**28-4*x**27-4*x**26-3*x**25-2*x**24-3*x**23-4*x**22-4*x**21-4*x**20-4*x**19-4*x**18-3*x**17+x**16-x**15-x**9-x**8+1,x)


def powers(c,M,p):
    """Power sums of roots from a monic polynomial with descending coefficients."""
    assert c[0]==1
    n=len(c)-1
    s=[n]
    for k in range(1,M+1):
        s.append((-sum(c[j]*s[k-j] for j in range(1,min(n,k-1)+1))
                  -(k*c[k] if k<=n else 0))%p)
    return s


def quotients(P,p):
    """Return the polynomial of all ordered off-diagonal root ratios."""
    n=P.degree()
    M=n*(n-1)
    assert M<p and P.gcd(P.diff()).degree()==0
    d=list(map(int,P.all_coeffs()))
    assert d[0]==1 and d[-1]%p
    k=pow(d[-1],-1,p)
    inv=[v*k%p for v in reversed(d)]
    a=powers(d,M,p)
    b=powers(inv,M,p)
    h=[(u*v-n)%p for u,v in zip(a,b)]
    # Invert Newton's identities. The leading coefficient never changes.
    c=[1]
    for i in range(1,M+1):
        c.append(-sum(c[j]*h[i-j] for j in range(i))*pow(i,-1,p)%p)
    R=Poly.from_list(c,x,modulus=p)
    # Inversion of (i,j) interchanges numerator and denominator.
    assert c==c[::-1] and R.eval(1)!=0
    return R


def verify(P,p,name):
    N=P.degree()
    R=quotients(P,p)
    # gcd(R,R') reduces every positive multiplicity by one.
    g=R
    degrees=[R.degree()]
    while g.degree():
        g=g.gcd(g.diff())
        degrees.append(g.degree())
    print(name,"N =",N,"gcd degrees =",degrees,"max multiplicity =",len(degrees)-1)
    print("R sha256 =",sha256(str([int(c)%p for c in R.all_coeffs()]).encode()).hexdigest())
    return len(degrees)-1


def char(A,p):
    return Poly.from_list([int(c)%p for c in A.charpoly().all_coeffs()],x,modulus=p)


def check(a,b,p):
    matrices,D,L=corner(2,2,a,b)
    assert L%p!=0
    A,B=matrices[:2]
    # B is the mixed-sign center. Each of these sectors occurs twice by spin reversal.
    assert A.charpoly()==matrices[3].charpoly() and B.charpoly()==matrices[2].charpoly()
    print("t =",a,"/",b,"mod",p,"reduced",a*pow(b,-1,p)%p)
    A4=A**4
    B4=B**4
    for weight in (0,1):
        P=char((D[0]**weight)*A4,p)*char((D[1]**weight)*B4,p)
        m=verify(P,p,"  D exponent "+str(weight))
        assert m<P.degree()//2


def main():
    p=1013
    y=588
    assert isprime(p)
    assert gf_irreducible_p(list(map(int,residual.all_coeffs())),3,ZZ)
    assert residual.eval(y)%p==0
    u=pow(y,8,p)
    assert u==167 and u not in (1,p-1)
    print("Words157 residual degree",residual.degree(),"irreducible modulo 3")
    print("residual(",y,") = 0 mod",p,"and q^8 =",u)
    check(2,9,p)
    check(u-1,u+1,p)
    # A positive control. The W=1, n=2 comparison has four eigenvalues.
    for n in (2,3,4):
        matrices,_,_=corner(1,n,2,9)
        P=char(matrices[0]**4,p)
        r=verify(P,p,"W=1 n="+str(n))
        assert r>=P.degree()//2


if __name__=="__main__":
    main()

