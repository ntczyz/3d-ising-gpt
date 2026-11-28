"""Independent exact tests of the connected first-excess subtraction."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import sympy as sp

def run(n,edges,split=None):
    states=range(1<<n); z=F(25,529)
    weights=[9**k*14**(len(edges)-k) for s in states
             for k in [sum(((s>>i)^(s>>j))&1 for i,j in edges)]]
    norm=sum(weights)
    c=[F(sum(w*(-1)**((s&a).bit_count()) for s,w in enumerate(weights)),norm) for a in states]
    pairs=[i for i in states if i.bit_count()==2]
    fours=[i for i in states if i.bit_count()==4]
    v={p:c[p] for p in pairs}
    cov=lambda a,b:c[a^b]-c[a]*c[b]
    C=sp.Matrix([[cov(p,q) for q in pairs] for p in pairs])
    yy=(sp.eye(len(pairs))-z*C).inv()*sp.Matrix(list(v.values()))
    y={p:F(q) for p,q in zip(pairs,yy)}
    delta={p:y[p]-v[p] for p in pairs}
    def B(p,q):
        return v[p]*v[q]+v[p]*delta[q]+delta[p]*v[q]
    raw=F(0); diagonal=F(0); cross=F(0)
    for A in fours:
        match=[(p,A^p) for p in pairs if (p&A)==p and p<A^p]
        D=c[A]+z*sum(cov(A,p)*y[p] for p in pairs)
        # Differentiate the FOURTH CUMULANT independently, including its
        # three pair products (zero-field symmetry along this perturbation).
        K4=c[A]-sum(c[p]*c[q] for p,q in match)
        def derivative(b):
            return cov(A,b)-sum(c[p]*cov(q,b)+cov(p,b)*c[q] for p,q in match)
        L=K4+z*sum(y[b]*derivative(b) for b in pairs)
        bs=[B(p,q) for p,q in match]
        assert L+sum(bs)==D
        value=L*L+2*L*sum(bs)+2*sum(a*b for a,b in combinations(bs,2))
        assert value==D*D-sum(b*b for b in bs)
        if split is not None and A&split and A&~split:
            assert value==0
        raw+=D*D
        cross+=value
    allpairs=sum(B(p,q)**2 for p in pairs for q in pairs)/2
    diagonal=sum(B(p,q)**2 for p in pairs for q in pairs if p&q)/2
    assert cross-diagonal==raw-allpairs
    S=sum(a*a for a in v.values()); v_delta=sum(v[p]*delta[p] for p in pairs)
    assert allpairs==v_delta**2 + S*(sum(b*b for b in y.values())-S)+S*S/2
    print(n,len(edges),*[float(t) for t in (raw,allpairs,cross-diagonal)])
    return cross-diagonal

if __name__=='__main__':
    square=[(0,1),(0,2),(1,3),(2,3)]
    both=square+[(i+4,j+4) for i,j in square]
    one=run(4,square)
    assert run(8,both,15)==2*one
    run(8,both+[(3,4)])
