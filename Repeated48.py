"""Exact rational-function transfer for a path with independently scaled activities."""
from functools import cache
from sympy import QQ, symbols, factor, Poly
from sympy.polys.fields import field

F,h=field("h",QQ)
@cache
def endpoint(weights,order,edges=None):
    n=len(weights)
    if edges is None:
        edges=tuple(3<<i for i in range(n-1))
    scale=[1]*(1<<n)
    for u in range(1,1<<n):
        i=(u&-u).bit_length()-1
        scale[u]=scale[u^(1<<i)]*weights[i]
    f=[[F.zero]*(order+1) for _ in scale]
    f[0][0]=F.one
    lam=[F.one]
    for k in range(order+1):
        if k:
            lam.append(sum((scale[u]*f[u][k-u.bit_count()] for u in range(1,len(scale))
                            if u.bit_count()<=k),F.zero))
        for s in range(1,len(scale)):
            d=h**(2*s.bit_count()-sum((s&e)==e for e in edges))
            rhs=sum((scale[u&~s]*f[u][k-(u&~s).bit_count()] for u in range(len(scale))
                     if u!=s and (u&~s).bit_count()<=k),F.zero)
            f[s][k]=(d*rhs-sum(lam[j]*f[s][k-j] for j in range(1,k+1)))/(1-d)
    return f[1][order]

def linked(weights):
    k=len(weights)
    return endpoint(weights,k)-endpoint(weights[:-1],k)

def decompose(d):
    weights=(1,)*(d+1)
    total=linked(weights)
    parts=[]
    for i in range(d+1):
        w=list(weights);w[i]=2
        scaled=linked(tuple(w))
        parts.append(scaled-total if i==0 else (scaled-2*total)/2)
    assert sum(parts)==total
    return parts

if __name__=='__main__':
    for d in (1,2):
        for i,val in enumerate(decompose(d)):
            print(d,i,factor(val.as_expr()),flush=True)

def shell_symbolic(d):
    from Excess47 import supports,kind,root,canonical,neighbors
    from collections import Counter
    from itertools import combinations
    @cache
    def raw(s):
        sites=[root]+[p for p in s if p!=root]
        edges=tuple((1<<i)|(1<<j) for i,j in combinations(range(len(sites)),2)
                    if sites[i] in neighbors(sites[j]))
        return endpoint((1,)*len(sites),d+1,edges)
    result=Counter()
    for s in supports(d):
        others=s-{root}
        result[kind(s,d)]+=sum((-1)**(len(others)-k)*raw(canonical({root,*u}))
                                for k in range(len(others)+1) for u in combinations(others,k))
    return result

if __name__=='__main__':
    for d in (1,2):
        v=shell_symbolic(d)
        assert v['path repetition']==4*(2**d-1)*sum(decompose(d))
        print("combined shell",d,factor(sum(v.values()).as_expr()),flush=True)

def invariant(val):
    from sympy import cancel, rem, invert
    H,V=symbols('h v')
    rel=H**2-(2+V)*H+1
    norm=val*(1-h**2)/h**2
    a,b=norm.as_expr().as_numer_denom()
    A=Poly(a,H,domain=QQ.frac_field(V))
    B=Poly(b,H,domain=A.domain)
    M=Poly(rel,H,domain=A.domain)
    result=(A.rem(M)*B.invert(M)).rem(M)
    assert result.degree()==0
    return factor(result.as_expr())

if __name__=='__main__':
    for d in (1,2):
        for val in [*decompose(d),sum(shell_symbolic(d).values())]:
            expr=invariant(val)
            num,den=expr.as_numer_denom()
            V=symbols('v')
            assert all(c<0 for c in Poly(num,V).all_coeffs())
            assert all(c>=0 for c in Poly(den,V).all_coeffs())
            print('invariant',d,expr)
if __name__=='__main__':
    from fractions import Fraction as Q
    from itertools import product
    from math import prod
    from Excess47 import direct
    for r in (Q(1,2),Q(25,39)):
        for d in (1,2):
            predicted=sum(shell_symbolic(d).values()).as_expr().subs(symbols('h'),r*r)
            assert predicted==direct(d,r,d+1)-direct(d-1,r,d+1)
    qs=[Q(1,3),Q(2,5),Q(1,7),Q(3,8)]
    cfg=range(16)
    diag=[Q(3,7)**(2*s.bit_count()-sum((s&e)==e for e in (3,6,12,9))) for s in cfg]
    def V(vec):
        return [sum(vec[t]*prod(q for j,q in enumerate(qs) if (s^t)>>j&1) for t in cfg) for s in cfg]
    vec=[Q(2*i-9,7) for i in cfg]
    sig=[(-1)**s.bit_count() for s in cfg]
    mv=[d*x for d,x in zip(diag,V(vec))]
    reversed_vec=[x/d for x,d in zip(V([p*x/d for p,x,d in zip(sig,mv,diag)]),diag)]
    assert reversed_vec==[prod(1-q*q for q in qs)*p*x/d for p,x,d in zip(sig,vec,diag)]
    print('independent diamond transfer and exact reversal check passed')
