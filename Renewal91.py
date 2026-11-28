"""First collision renewal for three monotone paths between cubic-lattice ports."""
from functools import lru_cache
from itertools import product
from math import comb, prod


@lru_cache(None)
def paths(start,end):
    a,b,c=(v-u for u,v in zip(start,end))
    if min(a,b,c)<0:
        return 0
    return comb(a+b+c,a)*comb(b+c,b)


def free(start,end):
    # The three walkers keep their labels. The target is a multiset;
    # dividing by its stabilizer counts distinct assignments exactly once.
    (a,b,c),(d,e,f),(g,h,i)=[[paths(p,q) for q in end] for p in start]
    perm=a*(e*i+f*h)+b*(d*i+f*g)+c*(d*h+e*g)
    multiplicity=6 if end[0]==end[1]==end[2] else 2 if len(set(end))==2 else 1
    return perm//multiplicity


def renewal(v):
    source=((1,0,0),(0,1,0),(0,0,1))
    target=tuple(tuple(x-y for x,y in zip(v,p)) for p in source)
    n=sum(v)
    layers=[[] for _ in range(n+1)]
    for p in product(*(range(x+1) for x in v)):
        layers[sum(p)].append(p)
    hits=[]
    for layer in layers[2:n-1]:
        current=[]
        for a,b in product(layer,repeat=2):
            state=(a,a,b)
            count=free(source,state)
            if not count or not free(state,target):
                continue
            count-=sum(mult*free(prev,state) for prev,mult in hits)
            assert count>=0
            if count: current.append((state,count))
        hits.extend(current)
    unrestricted=free(source,target)
    allowed=unrestricted-sum(mult*free(state,target) for state,mult in hits)
    words=paths((0,0,0),v)
    signed=words**3*prod(v)//(n**3*(n-1)**2)
    assert 0<signed<=allowed and (allowed-signed)%2==0
    return unrestricted,allowed,signed,(allowed-signed)//2


if __name__=='__main__':
    for v in [(1,1,1),(2,1,1),(2,2,1),(2,2,2),(3,3,3)]:
        print(v,*renewal(v),flush=True)
