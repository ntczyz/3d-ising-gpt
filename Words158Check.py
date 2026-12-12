"""Exact checks for the signed split, principal updates and parity recurrence."""
from itertools import product
from math import prod, isqrt
from pathlib import Path
import json
import sympy as s


def layer(w,n,t):
    X = range(1<<w)
    def spin(a,i): return 1-2*((a>>i)&1)
    V = s.Matrix([[prod((1+t*spin(a,i)*spin(b,i))/2 for i in range(w)) for b in X] for a in X])
    D = [prod(1+t*spin(a,i)*spin(a,i+1) for i in range(w-1)) for a in X]
    K = C = s.eye(1)
    for k in range(1,n+1):
        prev=C
        tails=list(product(X,repeat=k-1))
        def wire(x,a):
            return prod(D[y]*V[p,y] for p,y in zip((x,)+a,a))
        diag = [s.diag(*(wire(x,a) for a in tails)) for x in X]
        core = s.diag(*(D[x]*diag[x]*C*diag[x] for x in X))
        K = s.kronecker_product(V,K)
        C = K*core*K.T
    lines = list(product(X,repeat=n))
    weight = s.diag(*(wire(0,a) for a in lines))
    def signs(words):
        return s.diag(*((-1)**sum(y.bit_count() for y in a) for a in words))
    return C,weight,prev,diag,D,lines,signs(lines),signs(tails)


def tau(P,W):
    return (s.eye(P.rows)-W*P).det(method="domain-ge")


def recover(P,W):
    r=P.rows
    I=s.eye(r)
    d=tau(P,W)
    assert d>0
    loss = []
    for i in range(r):
        L=s.zeros(r); L[i,i]=1
        loss.append(d-tau(P,W+L))
    out=s.zeros(r)
    for i in range(r):
        out[i,i]=loss[i]/d
        for j in range(i):
            L=s.zeros(r); L[i,i]=L[j,j]=1
            v=((d-loss[i])*(d-loss[j])-d*tau(P,W+L))/d**2
            a,b=int(v.p),int(v.q)
            assert isqrt(a)**2==a and isqrt(b)**2==b
            out[i,j]=out[j,i]=s.Rational(isqrt(a),isqrt(b))
    assert out*(I-W*P)==P
    return out


def cube(C,W):
    # Activate one index per step. Only tau, one- and two-index extensions are stored.
    assert W.is_diagonal() and all(u>0 for u in W.diagonal())
    T=s.eye(C.rows)-W*C
    active=list(range(C.rows))
    d=1
    a={i:T[i,i] for i in active}
    b={(i,j):T[i,i]*T[j,j]-T[i,j]*T[j,i] for i in active for j in active if i<j}
    while active:
        k=active.pop(0)
        def delta(i,j):
            return a[i]*a[j]-d*b[i,j]
        def triple(i,j):
            v=delta(k,i)*delta(k,j)*delta(i,j)
            u=s.Rational(isqrt(int(v.p)),isqrt(int(v.q)))
            assert u*u==v
            return (a[k]*a[i]*a[j]-a[k]*delta(i,j)-a[i]*delta(k,j)-a[j]*delta(k,i)-2*u)/d**2
        d,a,b=a[k],{i:b[k,i] for i in active},{(i,j):triple(i,j) for i in active for j in active if i<j}
        assert d>0
    return d


def check(w,n,t):
    C,W,prev,dx,D,lines,pi,tail_sign=layer(w,n,t)
    z=s.Rational(1,1000)
    full=tau(C,z*W)
    assert cube(C,z*W)==full
    left=[i for i,a in enumerate(lines) if not a[0]&1]
    right=[lines.index((lines[i][0]^1,)+lines[i][1:]) for i in left]
    m=len(left)
    A=C.extract(left,left)
    B=C.extract(right,right)
    F=z*W.extract(left,left)
    G=z*W.extract(right,right)
    r=(1+t)/2
    s0=(1-t)/2
    P=(r**2*A-s0**2*B)/(r**4-s0**4)
    Q=(r**2*B-s0**2*A)/(r**4-s0**4)
    assert all(u>0 for u in (*P,*Q))
    assert C.extract(left,right)==r*s0*(P+Q)
    assert tau(C.extract(left+right,left+right),s.diag(F,-F))==tau(P,t*F)*tau(Q,-t*F)
    L=s0**2*recover(P,t*F)+r**2*recover(Q,-t*F)
    assert tau(P,t*F)*tau(Q,-t*F)*tau(L,F+G)==full
    roots=sorted(set(-a/b for a,b in zip(F.diagonal(),G.diagonal())))
    for l in roots:
        R=F+l*G
        keep=[i for i,d in enumerate(R.diagonal()) if d!=0]
        d=tau(L.extract(keep,keep),R.extract(keep,keep)) if keep else s.Integer(1)
        assert tau(C.extract(left+right,left+right),s.diag(F,l*G))==tau(P,t*F)*tau(Q,-t*F)*d
    cp=prod(tau(prev,z*t**(w*n)*(-1)**x.bit_count()*D[x]*tail_sign*dx[x]**2)
            for x in range(1<<w))
    assert tau(C,z*pi)==cp
    return dict(width=w,n=n,t=str(t),z=str(z),size=C.rows,physical_det=str(full),
                cancellation_points=[str(x) for x in roots],
                remaining_sizes=[sum(1 for d in (F+l*G).diagonal() if d!=0) for l in roots],
                exact_checks=True)


if __name__=="__main__":
    rows=[check(w,n,t) for w,n in ((1,3),(2,1),(2,2),(3,1))
          for t in (s.Rational(1,4),s.Rational(2,3))]
    for a in rows:
        print(a["width"],a["n"],a["t"],a["size"],a["cancellation_points"],a["remaining_sizes"])
    Path(__file__).with_suffix(".json").write_text(json.dumps(rows,indent=2)+"\n",encoding="utf8")

