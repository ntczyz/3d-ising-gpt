"""Certified finite-memory majorants of self-avoiding branch counts on Z^3."""
from fractions import Fraction
import numpy as np


def canonical(word):
    axes={}
    out=[]
    for d in word:
        if abs(d) not in axes:
            axes[abs(d)]=(len(axes)+1)*(1 if d>0 else -1)
        out.append(axes[abs(d)]*(1 if d>0 else -1))
    return tuple(out)


def can_append(w,d):
    balance=[0,0,0]
    for step in (d,)+w[::-1]:
        balance[abs(step)-1]+=1 if step>0 else -1
        if not any(balance): return False
    return True


def automaton(m):
    words={()}
    directions=(1,-1,2,-2,3,-3)
    for _ in range(m):
        words={canonical(w+(d,)) for w in words for d in directions if can_append(w,d)}
    words=sorted(words)
    index={w:i for i,w in enumerate(words)}
    nxt=[[index[canonical(w[1:]+(d,))] for d in directions if can_append(w,d)] for w in words]
    return words,nxt


def run(m):
    words,nxt=automaton(m)
    edges=np.array([r+[len(words)]*(6-len(r)) for r in nxt],dtype=int)
    v=np.ones(len(words))
    for _ in range(32):
        v=np.append(v,0)[edges].sum(axis=1)
        v/=max(v)
    weights=np.rint(v*1000000).astype(np.int64)
    if min(weights)==0:
        weights=np.maximum(weights,1)
    sums=np.append(weights,0)[edges].sum(axis=1)
    # The eigenvector estimate only proposes integers. Acceptance is exact.
    upper=max((int(s)*100000+int(w)-1)//int(w) for s,w in zip(sums,weights))
    assert all(100000*int(s)<=upper*int(w) for s,w in zip(sums,weights))
    print(m,len(words),upper/100000,"threshold",100000/upper,flush=True)
    return words,nxt,weights,upper


if __name__=="__main__":
    for m in (3,5,7,9):
        run(m)
    words,rows=automaton(9)
    v=[1]*len(words)
    for _ in range(12):
        v=[sum(v[j] for j in row) for row in rows]
    assert len(words)==39640 and (min(v),max(v))==(25906455,155358289)
    assert all(25*sum(v[j] for j in row)<=119*x for x,row in zip(v,rows))
    t=Fraction(2107,10000)
    assert (Fraction(119,25)*t)**2 < (1+t**4)*(1+2*t**4/(1+t**6))
