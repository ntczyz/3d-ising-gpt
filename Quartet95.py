"""Exact normalized 4x4x4 Ising polynomial on the planar self-dual line."""
from itertools import product
from pathlib import Path
import numpy as np
from sympy import prevprime


def geometry(L):
    sites=list(product(range(L),repeat=2))
    states=range(1<<len(sites))
    cut=[]
    for axis in range(2):
        pairs=[]
        for i,p in enumerate(sites):
            q=list(p)
            q[axis]=(q[axis]+1)%L
            pairs.append((i,sites.index(tuple(q))))
        cut.append(np.array([sum(((s>>i)^(s>>j))&1 for i,j in pairs) for s in states]))
    return cut


def walsh(x,p):
    result=x.copy()
    step=1
    while step<len(x):
        blocks=result.reshape(-1,2*step)
        a,b=blocks[:,:step],blocks[:,step:]
        add=(a+b)%p
        b[:]=(a-b)%p
        a[:]=add
        step*=2
    return result


def value(v,i,p,cut):
    cx,cy=cut
    area=(len(cx)-1).bit_length()
    def weight(w,n):
        values=np.array([pow((1+w)%p,area-k,p)*pow((1-w)%p,k,p)%p
                         for k in range(area+1)],dtype=np.int64)
        return values[n]
    sign=1-2*((cx+cy)//2%2)
    D=weight(v,cx)*weight(i*v,cy)%p*sign
    F=walsh(D,p)
    R=walsh(F*F%p,p)*pow(len(D),-1,p)%p
    flipped=R[::-1]
    return int(np.sum(flipped*walsh(flipped,p)%p))%p


def fit(xs,ys,p):
    ans=[0]*len(xs)
    basis=[1]
    for x,y in zip(xs,ys):
        eval_at=lambda c: sum(t*pow(x,j,p) for j,t in enumerate(c))%p
        factor=(y-eval_at(ans))*pow(eval_at(basis),-1,p)%p
        for k,t in enumerate(basis): ans[k]=(ans[k]+factor*t)%p
        basis=[(a-x*b)%p for a,b in zip([0]+basis,basis+[0])]
    return ans


def polynomial():
    cut=geometry(4)
    modulus=1
    coeff=[0]*33
    p=1000000000
    while modulus<=2**129:
        p=int(prevprime(p))
        if p%4!=1: continue
        i=next(w for j in range(2,100) if (w:=pow(j,(p-1)//4,p))**2%p==p-1)
        vs=range(33)
        xs=[pow(v,4,p) for v in vs]
        assert len(set(xs))==33
        baseline=value(0,i,p,cut)
        assert baseline==pow(2,48,p)
        ys=[value(v,i,p,cut)*pow(baseline,-1,p)%p for v in vs]
        residues=fit(xs,ys,p)
        coeff=[a+modulus*((b-a)*pow(modulus,-1,p)%p) for a,b in zip(coeff,residues)]
        modulus*=p
    coeff=[a if 2*a<modulus else a-modulus for a in coeff]
    assert coeff==coeff[::-1] and sum(coeff)==2**64 and coeff[0]==1
    return coeff


if __name__=="__main__":
    c=polynomial()
    print(c)
    print("Q(-1)",sum(t*(-1)**j for j,t in enumerate(c)))
    file=Path(__file__).with_suffix(".csv")
    output="power,coefficient\n"+"".join(f"{k},{v}\n" for k,v in enumerate(c))
    if file.exists(): assert file.read_text()==output
    else: file.write_text(output,encoding="ascii")
