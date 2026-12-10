"""Finite-memory self-avoiding upper bounds in the uneliminated directions of a slab."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import numpy as np
from scipy.sparse import csr_matrix

STEPS=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))


def group():
    for perm,ex,ey,ez in product(range(2),(-1,1),(-1,1),(-1,1)):
        def act(p):
            x,y,z=p
            return (ex*y,ey*x,ez*z) if perm else (ex*x,ey*y,ez*z)
        yield tuple(STEPS.index(act(p)) for p in STEPS),ez<0


def advance(d,z,directions):
    pos=(0,0,z)
    seen={pos}
    for k in directions:
        pos=tuple(a+b for a,b in zip(pos,STEPS[k]))
        seen.add(pos)
    for k,step in enumerate(STEPS):
        new=tuple(a+b for a,b in zip(pos,step))
        if 0<=new[2]<d and new not in seen:
            yield k


def automaton(d,m):
    transforms=tuple(group())
    @lru_cache(None)
    def canon(z,dirs):
        return min((d-1-z if rev else z,tuple(p[k] for k in dirs)) for p,rev in transforms)
    states={canon(z,()) for z in range(d)}
    for _ in range(m):
        states={canon(z,walk+(k,)) for z,walk in states for k in advance(d,z,walk)}
    states=sorted(states)
    index={s:i for i,s in enumerate(states)}
    edges=[]
    for i,(z,walk) in enumerate(states):
        for k in advance(d,z,walk):
            dst=canon(z+STEPS[walk[0]][2],walk[1:]+(k,))
            edges.append((i,index[dst]))
    rows,cols=np.array(edges).T
    return csr_matrix((np.ones(len(cols),dtype=np.int64),(rows,cols)),shape=(len(states),len(states))),states


def certify(d,m):
    mat,states=automaton(d,m)
    v=np.ones(len(states))
    for _ in range(180):
        v=mat@v
        v/=v.max()
    q=np.maximum(1,np.ceil(v*10**7).astype(np.int64))
    image=mat@q
    # Exact integer certificate for a uniform per-step growth upper bound.
    bound=int(((image*10000+q-1)//q).max())
    assert np.all(10000*image<=bound*q)
    return dict(width=d,memory=m,states=len(states),growth_bound_numerator=bound,
                denominator=10000,min_weight=int(q.min()),max_weight=int(q.max()))


if __name__=='__main__':
    records=[certify(d,m) for m in (1,3,5) for d in (3,4,5,6,7,8)]
    records.extend(certify(d,7) for d in (6,7))
    Path(__file__).with_suffix('.json').write_text(json.dumps(records,indent=2)+'\n')
    print([(r['width'],r['memory'],r['states'],r['growth_bound_numerator']) for r in records])
