"""Exact labelled pair partitions of vertical legs.
Weights count admissible layers on the line and on simple even cycles.
No fitting of eigenvalue data. Stdlib only.
"""
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from math import factorial
from collections import Counter
from Build189 import save

def parts(letters):
    if not letters:
        yield ()
        return
    for r in range(1,len(letters),2):
        for more in combinations(letters[1:],r):
            block=(letters[0],)+more
            rest=tuple(i for i in letters[1:] if i not in more)
            for p in parts(rest): yield (block,)+p

@lru_cache(None)
def lifts(graph,H):
    # Root fixed to zero. Every vertex must use +/-1 along a chosen tree.
    n=len(graph)
    given={0:0}
    steps=[]
    while len(given)<n:
        i=max((i for i in range(n) if i not in given),key=lambda i:sum(v in given for v in graph[i]))
        prev=tuple(v for v in graph[i] if v in given)
        if not prev:return 0
        given[i]=0
        steps.append((i,prev))
    def count(k):
        if k==len(steps):return 1
        i,prev=steps[k]
        s=0
        for w in (1,-1):
            z=given[prev[0]]+w
            if all(abs(z-given[j])==1 or (H and abs(z-given[j])==H-1) for j in prev[1:]):
                given[i]=z%H if H else z
                s+=count(k+1)
        return s
    return count(0)

def partition_type(p):
    return ''.join(str(i) for i in sorted(map(len,p),reverse=True))
def incidence(p,q,m):
    u=[0]*m
    v=[0]*m
    for i,t in enumerate(p):
        for x in t:u[x]=i
    for i,t in enumerate(q):
        for x in t:v[x]=i+len(p)
    es=Counter(zip(u,v))
    graph=[[] for _ in range(len(p)+len(q))]
    for a,b in es:
        graph[a].append(b)
        graph[b].append(a)
    return tuple(tuple(sorted(c)) for c in graph),''.join(map(str,sorted(es.values(),reverse=True)))
def compute(m):
    partitions=tuple(parts(tuple(range(m))))
    compact=Counter()
    hlist=[0]+list(range(4,m+1,2))
    totals=Counter()
    for i,p in enumerate(partitions):
        a=partition_type(p)
        for j in range(i,len(partitions)):
            q=partitions[j]
            b=partition_type(q)
            graph,w=incidence(p,q,m)
            inf=lifts(graph,0)
            if not inf:continue
            hmax=max(max(map(len,p)),max(map(len,q)))
            mult=2 if i!=j else 1
            word='/'.join(sorted((a,b)))+'/'+w
            if m>=4:assert lifts(graph,4)==2**(len(graph)-1)
            compact[word]+=mult*inf
            for H in hlist[1:]:
                gap=lifts(graph,H)-inf
                assert gap>=0
                if gap:
                    assert hmax<=m-H+2
                    totals[H,hmax,tuple(sorted((a,b))),w]+=mult*gap
    scale=2*factorial(m-1)
    grouped={}
    for (H,hmax,ab,w),value in sorted(totals.items()):
        grouped.setdefault(H,{})['/'.join(ab)+'/'+w]=str(Fraction(value,scale))
    for H in grouped:
        if H==m:assert list(grouped[H].values())==['1']
        if H==m-2:
            by=Counter()
            for (L,d,ab,w),val in totals.items():
                if L!=H:continue
                assert int(w[0]) in [1,2,3]
                i=ab[0].count('4')+ab[1].count('4')
                if i==2:assert w[0]=='3'
                by[i]+=Fraction(val,scale)
            assert by=={0:m,1:m,2:Fraction(m,6)},by
    return dict(partitions=len(partitions),energy={k:str(Fraction(v,scale)) for k,v in sorted(compact.items())},
          period_minus_line=grouped)
def main():
    rows={}
    for m in (2,4,6,8):
        rows[m]=compute(m)
        print(m,rows[m]['partitions'],len(rows[m]['energy']),rows[m]['period_minus_line'].get(m-2),flush=True)
    save('Winding',rows)
if __name__=='__main__':
    if not __debug__:raise ValueError('assertions required')
    main()
