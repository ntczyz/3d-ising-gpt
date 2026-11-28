"""Four equivalent arms, tested exactly at a finite-fugacity resonance."""
from itertools import product
from sympy import I,Matrix,Rational as Q,eye,zeros,cancel,expand
from math import prod
def clean(x):return cancel(x).expand(complex=True).simplify()
def symmetric_power(M,n=4):
    masks=list(product((0,1),repeat=n))
    return Matrix(n+1,n+1,lambda i,j:clean(sum(prod(M[a,b] for a,b in zip((1,)*i+(0,)*(n-i),s)) for s in masks if sum(s)==j)))
def run():
    h=(3+4*I)/5;y=Q(7,25)
    def site(d):return Matrix([[1,1],[d*y,d]])
    a=clean((1+h**2)/(1+I)); b=clean(I*a)
    U=Matrix([[1,1],[a-1,b-1]])
    A=(U.inv()*site(h**2)*U).applyfunc(clean)
    assert A==Matrix.diag(a,b)
    B=(h**2*symmetric_power((U.inv()*site(h)*U).applyfunc(clean))).applyfunc(clean)
    shell=clean(a**4)
    assert shell==clean(b**4)
    diag=[clean(a**(4-k)*b**k) for k in range(5)]
    R=(shell*eye(5)-B).inv()*B;R=R.applyfunc(clean)
    assert R[4,0]==R[0,4]==0
    near=((2*shell*eye(5)-B).inv()*B).applyfunc(clean)
    assert near[4,0]!=0
    # One marked excursion vanishes; two can pass through the other bare modes.
    A=Matrix.diag(*diag)
    H=A*R
    indirect=clean(sum(H[4,k]*H[k,0]/(shell-diag[k]) for k in (1,2,3)))
    # Include lambda dependence at the shifted root only when doing degenerate perturbation.
    derivative=(-A*(shell*eye(5)-B).inv()*R).applyfunc(clean)
    print('shell',shell,'one excursion',R[4,0],'off-shell nonzero',near[4,0]!=0)
    print('two-excursion offdiag/shell',clean(indirect/shell),
          'diagonal first-order equal',clean(H[4,4]-H[0,0])==0)
    print('direct derivative nonzero',derivative[4,0]!=0)
if __name__=='__main__':run()

def unequal():
    from sympy import kronecker_product as kron
    h=Q(1,2)
    qs=(Q(3,5),Q(5,13),Q(7,25),Q(8,17))
    complements=(Q(4,5),Q(12,13),Q(24,25),Q(15,17))
    assert all(q*q+c*c==1 for q,c in zip(qs,complements))
    B=h**2*kron(*(Matrix([[1,q],[h*q,h]]) for q in qs))
    j=Matrix([[0,1],[-1,0]])
    J=kron(j,j,j,j)
    paired=J*B.T*J.inv()
    shell=-h**4*prod(complements)
    Id=eye(16)
    assert B*paired==shell**2*Id
    for l in (shell,2*shell):
        R=(l*Id-B).inv()*B
        denom=(l*Id-B)*(l*Id-paired)
        assert (R+J*R.T*J.inv()+Id)*denom==(l*l-shell*shell)*Id
        if l==shell:assert R+J*R.T*J.inv()==-Id
    print('unequal physical arms, full 16x16 rational identity verified')
if __name__=='__main__':unequal()
