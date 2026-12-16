"""Small keys, memoized exact perfect matchings at the last possible cost.
Use the same star identity as Orbit190. The stored table omits traversal statistics.
"""
from Orbit190 import transitions,dist
from math import comb
from CheckOrbit190 import save,plane,chord,cubic
from time import perf_counter
from functools import cache
from itertools import chain
import sys

def perfect(A):
    rows=[sum(1<<i for i,x in enumerate(A) if x!=v and dist(v,x)==1) for v in A]
    if not all(rows):return 0
    @cache
    def count(mask):
        if not mask:return 1
        i=(mask&-mask).bit_length()-1
        less=mask^(1<<i)
        choices=less & rows[i]
        p=0
        while choices:
            b=choices&-choices
            p+=count(less^b)
            choices^=b
        return p
    n=count((1<<len(A))-1)
    count.cache_clear()
    return n

def project(K):
    assert K%2==1 and K<=127
    md=(K+1)//2
    zero=(0,)*md
    unit=(1,)*md
    storage={}
    stamp=perf_counter()
    def stats():
        print('states',len(storage),'elapsed',int(perf_counter()-stamp),flush=True)
    def solve(A,k):
        if not A:return unit if k==0 else zero
        if not k:return zero
        d=len(A[0])
        # Every tuple at a cache entry has this same width d>=1.
        key=bytes((k,d))+bytes(chain.from_iterable(A))
        old=storage.get(key)
        if old is not None:return old
        if len(A)==k*2:
            p=perfect(A)
            rec=(0,)*(d-1)+(p,)*(md-d+1) if p else zero
        else:
            out=list(zero)
            for B,m,b,s,w in transitions(A,k,md):
                r=solve(B,m)
                if r is zero:continue
                for n in range(d+b+s,md+1):
                    if r[n-1]:out[n-1]+=w*(2**s)*comb(n-d,b)*comb(n-d-b,s)*r[n-1]
            rec=tuple(out) if any(out) else zero
        storage[key]=rec
        if len(storage)%100000==0:stats()
        if len(storage)>3400000:raise MemoryError('explicit compact-table limit')
        return rec
    rows=[]
    for k in range(1,K+1,2):
        v=solve(((0,),(1,)),k)
        dif=list(v)
        co=[]
        while dif:
            co.append(dif[0])
            dif=[b-a for a,b in zip(dif,dif[1:])]
        assert not any(co[(k+1)//2:])
        rows.append(dict(degree=k,values=v,newton=co[:(k+1)//2]))
        print(k,co[:(k+1)//2],flush=True)
        stats()
    storage.clear()
    return rows

def test(K):
    rows=project(K)
    from pathlib import Path
    import json
    other=json.loads(Path('Orbit190.json').read_bytes())['rows']
    small=plane(K)
    values=cubic()
    for k,r in enumerate(rows):
        assert r['newton'][-1]==chord(k)
        assert r['values'][:3]==(int(k==0),small[k],values[k])
        if k<len(other):assert r['newton']==other[k]['newton']
        for n,w in enumerate(r['values'],1):
            assert w==sum(comb(n-1,j)*z for j,z in enumerate(r['newton']))
    save('CompactLong' if K==15 else 'Compact',dict(rows=rows,independent_2d=small,
        independent_3d=values[:len(rows)]))
if __name__=='__main__':test(15 if '--long' in sys.argv else 11)
