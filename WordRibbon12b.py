"""Exact polynomials for the two common-cut diamond modules."""
from sympy import ZZ, Poly, symbols
from sympy.polys.matrices import DomainMatrix
from PartitionDesign12 import A,B,geometry,D,minus,mask_list

t=symbols("t")
R=ZZ.poly_ring(t)
v=R.gens[0]
def layer(word,n):
    L,LS=geometry(word)(n); H,HS=geometry(word)(n+1)
    term=[(0,0,0)]
    for i,x in enumerate(L):
        for j,y in enumerate(H):
            if minus(y,x) in D and (x not in LS or y not in HS):
                term += [(a^(1<<i),b^(1<<j),k+1) for a,b,k in term]
    l,r=mask_list(len(L)),mask_list(len(H))
    ar=[[R.zero for _ in r] for _ in l]
    for a,b,k in term:
        if a in l and b in r: ar[l.index(a)][r.index(b)]+=v**k
    return DomainMatrix(ar,(len(l),len(r)),R)

def partial(word,i,j):
    M=layer(word,i)
    for n in range(i+1,j): M=M*layer(word,n)
    return M

def reduced():
    P=partial(A,0,3)
    assert P==partial(B,0,3)
    U=P.extract(range(8),[0,2])
    z=R.zero
    scale=2*(1+v**4)
    V=DomainMatrix([[scale,2*v**2*(1+v**2),z,z],
                    [z,z,scale,(1+v**2)*(1+v**4)]],(2,4),R)
    assert U*V==P*scale
    return [V*partial(word,3,12)*U for word in (A,B)]

if __name__=='__main__':
    a,b=reduced()
    delta=(a*b-b*a).det()
    p=Poly(R.to_sympy(delta),t)
    assert p.eval(ZZ(0))==0
    print("degree",p.degree())
    for h in [Poly(t,t),Poly(t-1,t),Poly(t+1,t),Poly(t**4+1,t)]:
        e=0
        while True:
            q,r=p.div(h)
            if not r.is_zero: break
            p=q;e+=1
        print(str(h.as_expr()),e)
    print("residual degree",p.degree(),"signs",set(int(a>0) if a!=0 else 0 for a in map(int,p.all_coeffs())))
    # x=t/(1-t) maps positive x to 0<t<1. The homogenized coefficients
    # of (1+x)^d p(x/(1+x)) are an integer sign certificate.
    from math import comb
    co=[int(a) for a in reversed(p.all_coeffs())]
    cert=[sum(co[i]*comb(p.degree()-i,j-i) for i in range(j+1))
          for j in range(len(co))]
    print("positive,zero,negative",sum(i>0 for i in cert),cert.count(0),sum(i<0 for i in cert))
