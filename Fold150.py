"""High-temperature Perron jet on actual 3-by-(n+1) Ising sections.
No graph leading-term formula enters the computation; the assertions follow
a direct Walsh fixed-point iteration and logarithm with integer coefficients.
"""
import json
from pathlib import Path
import numpy as np


def induced(n):
    return [(x,0) for x in range(n+1)]+[(x,1 if x%2==0 else -1) for x in range(1,n)]


def calc(n,rect=True):
    target=induced(n)
    sites=([(x,y) for x in range(n+1) for y in (-1,0,1)] if rect else target)
    labels={p:1<<i for i,p in enumerate(sites)}
    edges=[labels[x,y]^labels[x+a,y+b] for x,y in sites
           for a,b in ((0,1),(1,0)) if (x+a,y+b) in labels]
    mask=sum(labels[p] for p in target)
    assert sum(e&mask==e for e in edges)==2*n-1
    d=4*n-1
    L=1<<len(sites)
    states=np.arange(L)
    bysize=[np.array([s for s in range(L) if s.bit_count()==k],dtype=np.int64)
            for k in range(2,min(d,len(sites))+1,2)]
    v=np.zeros((L,d+1),dtype=object)
    v[0,0]=1
    for step in range(d//2+1):
        h=v.copy()
        for e in edges:
            h[:,1:]+=h[states^e,:-1]
        y=np.zeros_like(v)
        for k,sub in enumerate(bysize,1):
            y[sub,2*k:]=h[sub,:d+1-2*k]
        # Normalize after applying V. Constant Walsh mode equals one.
        assert h[0,0]==1
        y[0,0]=1
        y[0,1:]=h[0,1:]
        nonzero=[i for i in range(1,d+1) if h[0,i]]
        for j in range(1,d+1):
            for i in nonzero:
                if i>j:break
                y[:,j]-=h[0,i]*y[:,j-i]
        if np.array_equal(y,v):break
        v=y
    else:
        raise AssertionError("truncated Perron series did not stabilize")
    # FWHT converts the normalized coefficients to the spin basis.
    block=1
    while block<L:
        q=v.reshape(-1,2,block,d+1)
        a=q[:,0].copy(); b=q[:,1].copy()
        q[:,0]=a+b; q[:,1]=a-b
        block*=2
    # Integer recurrence for d/dt log v times t.
    assert all(i==1 for i in v[:,0])
    z=np.zeros_like(v)
    signs=np.array([(-1)**((s&mask).bit_count()) for s in range(L)],dtype=object)
    coeff=[]
    for j in range(1,d+1):
        z[:,j]=j*v[:,j]
        for i in range(1,j):
            z[:,j]-=z[:,i]*v[:,j-i]
        r=int(signs@z[:,j])
        assert r%(L*j)==0
        coeff.append(r//(L*j))
    assert coeff==[0]*(d-1)+[(-2)**(n-1)]
    return {'n':n,'section':'3x'+str(n+1) if rect else 'induced_tree_only',
            'sites':len(sites),'edges':len(edges),'source':target,
            'updates_including_stability_check':step+1,'powers_t_1_to_'+str(d):coeff}


if __name__=='__main__':
    out=[calc(n) for n in (2,3,4)]+[calc(n,False) for n in (5,6)]
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    for row in out:
        print(row['section'],row['n'],row['updates_including_stability_check'],list(row.values())[-1][-1])
