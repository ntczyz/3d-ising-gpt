"""Guarded suffix swaps on a three-row corner. Independent all-entry tests."""
from itertools import product
from pathlib import Path
import json
import math
import sys
sys.dont_write_bytecode=True
import numpy as np
from Bridge159Common import rev, matrix


def trigger(x,m,positions):
    for k in sorted(positions):
        if k>=m and x[k]!=rev(x[k]) and all(x[j]==rev(x[j]) for j in range(k-m,k)):
            return k
    return len(x)


def perm(x,m,positions):
    k=trigger(x,m,positions)
    return x[:k]+tuple(rev(d) for d in x[k:])


def guard(n,m):
    rows=list(product(range(8),repeat=n))
    ix={u:i for i,u in enumerate(rows)}
    p=np.array([ix[perm(u,m,range(n))] for u in rows])
    assert np.array_equal(p[p],np.arange(len(p)))
    def energy(c,u):
        return sum((x^y).bit_count()+((y^(y>>1))&3).bit_count() for x,y in zip((c,)+u,u))
    for c in range(8):
        assert all(energy(c,u)==energy(c,rows[p[i]]) for i,u in enumerate(rows))
    return p


def real(n,t):
    """Direct boundary-column propagation, without inductive quadrant growth."""
    rows=list(product(range(8),repeat=n))
    d=np.array([((x^(x>>1))&3).bit_count() for x in range(8)])
    D=(1+t)**(2-d)*(1-t)**d
    V=np.array([[(1+t)**(3-(a^b).bit_count())*(1-t)**(a^b).bit_count()/8
                 for b in range(8)] for a in range(8)])
    rows=np.asarray(rows,dtype=int)
    N=len(rows)
    transition=np.kron(np.kron(V,V),V)
    lines=np.prod(D[rows],axis=1)*np.prod(V[rows[:,:-1],rows[:,1:]],axis=1)
    M=np.ones((N,N))
    for j in range(n-1,-1,-1):
        M=transition@(lines[:,None]*V[rows[None,:,j],rows[:,0,None]]*M)
    assert np.max(abs(M-M.T))<1e-10*np.max(M)
    return M


def evaluate():
    n=3
    pairs=[]
    for t in [.025,.05,.1,.15,.2,.218]:
        H=real(n,t)
        for m in [1,2]:
            p=guard(n,m)
            ratio=H[p,:]/H
            err=float(np.max(np.abs(np.log(ratio))))
            comm=float(np.max(np.abs(H[p,:]-H[:,p])/H))
            q=4.4*t
            bound=400/91*math.atanh(t)*q**(m+1)/(1-q)
            assert 0<err<=bound and comm<=2*math.sinh(bound)
            pairs.append(dict(n=n,t=t,m=m,moved=int(sum(p!=np.arange(len(p)))),
                              max_log_ratio=err,log_bound=bound,relative_commutator=comm))
    # A separate exact nonzero witness modulo 65537.
    H=matrix(n,1,4)
    for m in (1,2):
        p=guard(n,m)
        assert np.any(H[p,:]!=H[:,p])
    return pairs


def families():
    # Each position is fixed or active under reversal. A single representative
    # per binary pattern suffices for trigger decisions and orbit sizes.
    out=[]
    for m,n,r in [(1,9,3),(2,12,3)]:
        hist=[0]*(r+1)
        for pattern in product([0,1],repeat=n):
            indices=[range(n*i//r,n*(i+1)//r) for i in range(r)]
            targets=[trigger(pattern,m,s) for s in indices]
            k=sum(i<n for i in targets)
            orbit={pattern}
            for block in indices:
                orbit|={perm(x,m,block) for x in orbit}
            assert len(orbit)==2**k
            hist[k]+=1
        out.append(dict(m=m,n=n,r=r,patterns_by_active_blocks=hist))
    return out


if __name__=='__main__':
    data=dict(all_entries=evaluate(),groups=families())
    print(data['all_entries'][-2:],data['groups'])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
