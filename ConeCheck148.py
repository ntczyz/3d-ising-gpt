"""Exact internal-cone test for ThermoTail148 (7); Python stdlib only."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
import json


def masks(mask):
    part=mask
    while True:
        yield part
        if not part:
            return
        part=(part-1)&mask


def adj(points):
    return [(1<<i)|(1<<j) for i,p in enumerate(points)
            for j,q in enumerate(points[:i])
            if sum(abs(a-b) for a,b in zip(p,q))==1]


def spin(s,row):
    return (-1)**(s&row).bit_count()


def signed_step(terms,t,n,black,oldmask,edges):
    # U_new is inserted before the conjugation.  The incoming and
    # newly inserted operators have disjoint spatial support.
    out=defaultdict(Q)
    add=((1<<n)-1)^oldmask
    a=(1+t*t)/(2*t)
    b=(1-t*t)/(2*t)
    c=(1+t*t)/(1-t*t)
    d=2*t/(1-t*t)
    for (s,f),weight in terms.items():
        s=s|add
        f=f|(add&black)
        for g in masks(s):
            y=f^g
            cross=[e for e in edges if spin(e,y)<0]
            w=weight*a**(s.bit_count()-g.bit_count())*b**g.bit_count()
            for selected in range(1<<len(cross)):
                end=s
                for j,e in enumerate(cross):
                    if (selected>>j)&1:
                        end^=e
                h=selected.bit_count()
                out[end,y]+=w*c**(len(cross)-h)*(-d)**h
    return out


def multiply(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]


def half(t,level,right):
    # A half-plane has k² points at step k.  Earlier layers are prefixes.
    labels=[]
    H=[]
    layers=[]
    for k in range(1,level+1):
        labels.extend(((1+i if right else -i),y) for i in range(1,k+1)
                      for y in range(-k,k+1) if i+abs(y)==k)
        assert len(labels)==k*k
        layers.append(labels[:])
        H.extend((x,y,k) for x,y in labels)
    V,N=len(H),len(labels)
    full=(1<<N)-1
    rows=range(1<<N)
    black=sum(1<<i for i,(x,y) in enumerate(labels) if (x+y)%2==0)
    A=[[Q(i==j) for j in rows] for i in rows]
    terms={(0,0):Q(1)}
    horizontal=0
    old=0
    for layer in layers:
        n=len(layer)
        active=(1<<n)-1
        edges=adj(layer)
        horizontal+=len(edges)
        terms=signed_step(terms,t,n,black,old,edges)
        old=active
        # L / cosh(K)^|E|, padded with identity on unreached sites.
        def entry(i,j):
            if (i^j)&~active:
                return Q(0)
            Vedge=prod((1+t*spin(1<<a,i^j))/2 for a in range(n))
            return Vedge*prod(1+t*spin(e,j) for e in edges)
        A=multiply(A,[[entry(i,j) for j in rows] for i in rows])
    scale=(1-t*t)**(-horizontal)
    gram=multiply(list(zip(*A)),A)
    for i,j in product(rows,repeat=2):
        got=sum(terms.get((s,i^j),0)*spin(s,i) for s in rows)
        want=spin(full,i)*t**(-V)*scale*gram[i^black][j]
        assert got==want,(i,j,got,want)
    frob2=sum(x*x for row in A for x in row)*scale
    coefficient=terms[full,black]
    assert coefficient==t**(-V)*frob2/(1<<N)
    # Independently form every edge of the 3-D free set, count spins
    # by direct enumeration and remove a factor cosh(K) per edge.
    edges=adj(H)
    Zbar=sum(prod(1+t*spin(e,s) for e in edges) for s in range(1<<V))
    assert len(edges)==horizontal+V-N
    assert sum(map(sum,A))==Zbar/(1<<(V-N))
    return coefficient,Zbar,scale*Zbar**2/(1<<(2*(V-N))),frob2,H


def test(t,level):
    a,b=[half(t,level,right) for right in (False,True)]
    assert a[:4]==b[:4]
    coef,Zbar,sumA2,frob2=[x*y for x,y in zip(a[:4],b[:4])]
    H=a[4]+b[4]
    V=len(H)
    N=2*level*level
    edges=adj(H)
    # Full two-half free configuration sum, independent of factorization.
    assert Zbar==sum(prod(1+t*spin(e,s) for e in edges) for s in range(1<<V))
    assert coef==t**(-V)*frob2/(1<<N)
    lower=t**(-V)*sumA2/(1<<(3*N))
    assert coef>=lower>0
    assert 3*V-len(edges)==5*level**2+level
    return dict(t=t,level=level,N=N,V=V,edges=len(edges),free_Z_over_cosh=Zbar,
                sum_A_squared=sumA2,frobenius_squared=frob2,
                pauli_coefficient=coef,eq7_lower=lower,ratio=coef/lower)


if __name__=="__main__":
    values=[test(t,l) for l in (1,2) for t in (Q(1,4),Q(1,2),Q(2,3))]
    for row in values:
        print(row['level'],row['t'],row['pauli_coefficient'],row['eq7_lower'])
    Path(__file__).with_suffix(".json").write_text(
        json.dumps(values,default=str,indent=2)+"\n",encoding="utf-8")
