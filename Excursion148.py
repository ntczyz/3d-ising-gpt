"""Exact low-order planar contractions for the first excess vertical pair."""
from itertools import combinations
from functools import lru_cache
from math import comb
from pathlib import Path
import json
import numpy as np
from LocalBond147 import base,cost,corr,coeff,edge,dist


def near(r,limit):
    x,y=r
    return {(x+i,y+j) for i in range(-limit,limit+1)
            for j in range(-limit,limit+1) if abs(i)+abs(j)<=limit}


@lru_cache(None)
def a(x,y):
    return corr(edge(x,y)) if x!=y else (0,)*5


def series_sum(*terms):
    return tuple(sum(v) for v in zip(*terms))


def conv(x,y):
    return tuple(sum(x[j]*y[k-j] for j in range(k+1)) for k in range(5))


@lru_cache(None)
def aast(x,y):
    return series_sum(*(conv(a(x,t),a(t,y)) for t in near(x,2)|near(y,2)))


def overlap(p,q):
    common=set(p)&set(q)
    if len(common)==1:
        y,z=set(p)^set(q)
        return a(y,z),tuple(v-2*r for v,r in zip(aast(y,z),conv(corr(p),corr(q))))
    if p==q:
        return (0,)*5,tuple(-v for v in series_sum(*(aast(x,x) for x in p)))
    return (0,)*5,(0,)*5


def matrices():
    sites=sorted(near(base[0],2)|near(base[1],2))
    basis=[p for p in combinations(sites,2) if cost(p,base)<=2]
    assert len(basis)==32
    b=basis.index(base)
    K=np.array([[coeff(p,q) for q in basis] for p in basis]).transpose(2,0,1)
    V=K.copy()
    V[0]=0
    T,F=np.array([[overlap(p,q) for q in basis] for p in basis]).transpose(2,3,0,1)
    P=F+2*T
    L=sum_product(K,F+T)
    # The only H J^t entries additionally needed are rows b at orders 3,4.
    # For H_2 each star contributes -2.
    stars=[]
    for x,y in [base,base[::-1]]:
        for z,t in combinations(near(x,1)-set(base),2):
            stars.append(set(base)|{z,t})
    assert len(stars)==len(set(map(frozenset,stars)))==6
    for i,p in enumerate(basis):
        x=sum(-2 for s in stars if set(p)<=s and dist(*(s-set(p)))==1)
        L[3,b,i]+=x
        L[3,i,b]=L[3,b,i]
    # L_bb = -2 <S_b> sum_p K_bp <S_p> directly, since S_b^2=1.
    r=series_sum(*(conv(tuple(K[:,b,i]),corr(p)) for i,p in enumerate(basis)))
    L[:,b,b]=[-2*z for z in conv(corr(base),r)]
    assert tuple(r[:4])==(0,1,0,17)
    return b,V,L,P,4*len(stars)


def sum_product(A,B):
    return np.array([sum(A[j]@B[k-j] for j in range(k+1)) for k in range(5)])


def collect():
    b,V,L,P,H4=matrices()
    power=[np.zeros_like(V)]
    power[0][0]=np.eye(len(V[0]),dtype=int)
    for j in range(3):
        power.append(sum_product(power[-1],V))
    def table(A):
        return [[list(map(int,sum_product(sum_product(power[i],A),power[d-i])[2:5:2,b,b]))
                 for i in range(d+1)] for d in range(4)]
    K=V.copy()
    K[0]=power[0][0]
    D=sum_product(L,K)+sum_product(K,L)-sum_product(sum_product(K,P),K)
    D[4,b,b]+=H4
    return dict(L=table(L),Psi=table(P),D=table(D),H4=H4)


def compute(data,n):
    result=[]
    for k in range(2):
        term=n*data["H4"]*k
        for d in range(4):
            for i in range(d+1):
                g=comb(n+1,d+1)
                # Sum_{a+b=n-1} C(a+1,i) C(b+1,j)
                h=comb(n+2,d+1)-(int(i==0)+int(i==d))*comb(n+1,d)
                term+=2*g*data["L"][d][i][k]-h*data["Psi"][d][i][k]
        check=sum(2*comb(n,d)*data["L"][d][0][k]
                  +comb(n,d+1)*sum(q[k] for q in data["D"][d]) for d in range(4))
        assert term==check
        result.append(term)
    assert result[0]==4*(n-1)
    assert result[1]==-76+188*n+308*comb(n,2)+140*comb(n,3)
    return result


if __name__=="__main__":
    data=collect()
    data["spans"]={n:compute(data,n) for n in range(13)}
    print(data)
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
