"""Integer and polynomial checks for a corner with its two boundary half-weights."""
from itertools import product
from functools import lru_cache
import sympy as sp


def corner(W,n,p,q=1):
    """Return M_c with common denominator removed and report that denominator.

    W sites form an open chain. The two axes begin just outside c.
    All matrices have integer entries for integer p,q.  Values represent t=p/q.
    """
    spins=list(product((1,-1),repeat=W))
    D=[sp.prod(q+p*a*b for a,b in zip(x,x[1:])) for x in spins]
    V=sp.Matrix([[sp.prod(q+p*a*b for a,b in zip(x,y)) for y in spins] for x in spins])
    d=q**(W-1)
    v=(2*q)**W
    base=len(spins)
    K=C=sp.Matrix([[1]])

    @lru_cache(None)
    def wire(c,u):
        if not u:
            return 1
        return D[u[0]]*V[c,u[0]]*wire(u[0],u[1:])

    for h in range(n):
        tails=list(product(range(base),repeat=h))
        H=[]
        for c in range(base):
            A=sp.diag(*[wire(c,x) for x in tails])
            H.append(D[c]*A*C*A)
        K=sp.kronecker_product(V,K)
        C=K*sp.diag(*H)*K.T
        if not isinstance(p,int):
            C=C.applyfunc(sp.expand)
    lines=list(product(range(base),repeat=n))
    matrices=[sp.diag(*[wire(c,x) for x in lines])*C for c in range(base)]
    return matrices,D,d**(n*n+n)*v**(2*n*n+n)


def check():
    t=sp.Symbol('t')
    (A,A2),_,L=corner(1,2,t)
    P=A.charpoly().all_coeffs()
    T=sp.factor(A.trace())
    s=t**6*(1-t*t)**4*L**2/4**4
    assert sp.expand(P[0]-1)==0 and sp.expand(P[1]+T)==0
    assert sp.expand(P[3]+T*s)==sp.expand(P[4]-s*s)==0
    assert A.charpoly()==A2.charpoly()
    print("W=1 n=2 scale L =",L)
    print("trace(L M) =", T)
    print("second coefficient =",sp.factor(P[2]))
    print("paired product s =",sp.factor(s))
    print("pair-sum discriminant =",sp.factor(T*T-4*(P[2]-2*s)))
    # This t is a rational test value near tanh Kc, not an exact critical value.
    for w,n in [(1,2),(1,3),(2,2)]:
        matrices,D,L=corner(w,n,2,9)
        for j,A in enumerate(matrices[:2]):
            coeff=A.charpoly().all_coeffs()
            N=A.rows
            assert coeff[-1]>0
            tr=A.trace()
            assert tr==-coeff[1]
            reciprocal=coeff[-2]**(N//2)==(-tr)**(N//2)*coeff[-1]**(N//2-1)
            print("W =",w,"n =",n,"center =",j,"L =",L)
            print("trace(L M) =",tr,"tr((L M)^4) =",(A**4).trace())
            print("first reciprocal condition =",reciprocal)
            assert reciprocal==(w==1)
        if w==2:
            A,B=matrices[:2]
            assert (9**3+2**3)*B.trace() < (9**3-2**3)*A.trace()
            assert A.det()==B.det()
            print("ratio of traces =",sp.cancel(B.trace()/A.trace()))


if __name__=="__main__":
    check()

