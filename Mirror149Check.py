"""Exact comparison of normalized spin transfer and the three nonnegative gates."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import numpy as np


def parity(x):
    return x.bit_count()&1


def gates(N,edges,p,r):
    # exp(K)=(p/r)^2.  Use one integer denominator per whole gate.
    E=len(edges)
    M=1<<N
    U,W=p**4,r**4
    a,b=U+W,U-W
    dh,dv=(2*U)**E,(2*a*a)**N
    H=np.zeros((M*M,M*M),dtype=object)
    V=np.zeros_like(H)
    for A,G in product(range(M),repeat=2):
        i=M*A+G
        moves={A:1}
        for e in edges:
            if parity(G&e):
                moves={k:x*2*p*p*r*r for k,x in moves.items()}
            else:
                add={}
                for k,x in moves.items():
                    add[k]=add.get(k,0)+x*a
                    add[k^e]=add.get(k^e,0)+x*b
                moves=add
        for k,x in moves.items():
            H[i,M*k+G]=x
        moves={G:1}
        for j in range(N):
            if A&(1<<j):
                moves={k:x*2*a*b for k,x in moves.items()}
            else:
                moves={k^s:x*h for k,x in moves.items()
                       for s,h in ((0,a*a+b*b),(1<<j,a*a-b*b))}
        for k,x in moves.items():
            V[i,M*A+k]=x
        assert sum(H[i])*(p*p)**sum(parity(G&e) for e in edges)==dh*(r*r)**sum(parity(G&e) for e in edges)
        assert sum(V[i])*a**A.bit_count()==dv*b**A.bit_count()
    K=H@V@H
    assert (K.T==K).all() and (K>=0).all() and (K.sum(axis=1)<=dh*dh*dv).all()
    return K,dh*dh*dv


def direct(N,edges,p,r):
    M=1<<N
    # H exp(-K |E|/2) on both sides. V has alignment probability p^4/(p^4+r^4).
    S=np.zeros((M,M),dtype=object)
    def half(x):
        bad=sum(parity(x&e) for e in edges)
        return (r*r)**bad*(p*p)**(len(edges)-bad)
    for x,y in product(range(M),repeat=2):
        d=(x^y).bit_count()
        S[x,y]=half(x)*half(y)*(p**4)**(N-d)*(r**4)**d
    return S,p**(4*len(edges))*(p**4+r**4)**N


def run(name,N,edges,p=3,r=2):
    M=1<<N
    edges=[(1<<i)|(1<<j) for i,j in edges]
    K,dk=gates(N,edges,p,r)
    S,ds=direct(N,edges,p,r)
    # Every entry for every input label: K Z = Z (T tensor T).
    Z=np.zeros_like(K)
    for A,G,x in product(range(M),repeat=3):
        Z[A*M+G,M*x+(x^G)]=(-1)**parity(A&x)
    assert ((K@Z)*ds**2==(Z@np.kron(S,S))*dk).all()
    tail=np.ones(M*M,dtype=object)
    power=np.identity(M,dtype=object)
    sample=[]
    for n in range(1,5):
        old=tail
        tail=K@old
        power=power@S
        prob=power.sum(axis=1)
        assert (tail<=dk*old).all()
        assert (tail*ds**(2*n)==(Z@np.kron(power[0],prob))*dk**n).all()
        sample.append(str(Fraction(int(tail[M*3]),dk**n)))
    return dict(graph=name,vertices=N,edges=len(edges),q=str(Fraction(p*p,r*r)),
                t=str(Fraction(p**4-r**4,p**4+r**4)),labels=M*M,
                matrix_entries=M**4,checked_survival_times=[1,2,3,4],
                example_root_pair=sample)


if __name__=="__main__":
    configs=[("triangle",3,[(0,1),(1,2),(2,0)]),
             ("square",4,[(0,1),(1,2),(2,3),(3,0)]),
             ("diamond",4,[(0,1),(1,2),(2,3),(3,0),(0,2)])]
    results=[run(*x) for x in configs]
    print([(x['graph'],x['labels'],x['matrix_entries']) for x in results])
    Path(__file__).with_suffix(".json").write_text(json.dumps(results,indent=2)+"\n",encoding='utf8')
