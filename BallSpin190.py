"""Finite subgraphs only. Star elimination from the physical vertex/edge list.
No path/chord classification in the calculation of the coefficients.
"""
from Rib190 import ball
from math import comb
from functools import lru_cache
from CheckOrbit190 import save
from itertools import combinations
from pathlib import Path
import json
import sys

def series(n,R,K):
    adj,level=ball(n,R)
    deg=list(map(len,adj))
    D=len(adj)
    # All distances in the finite induced graph, calculated by breadth-first search.
    L=[]
    for i in range(D):
        d=[10**6]*D
        d[i]=0;q=[i]
        for x in q:
            for y in adj[x]:
                if d[y]>d[x]+1:d[y]=d[x]+1;q.append(y)
        L.append(d)
    flips=[]
    for v in range(D):
        row=[]
        for k in range(1,deg[v]+1):
            row.append([((k%2)<<v)+sum(1<<j for j in X) for X in combinations(adj[v],k)])
        flips.append(row)
    @lru_cache(maxsize=300000)
    def join(A):
        if A==0:return 0
        p=A&-A;new=A^p;v=p.bit_length()-1
        if new.bit_count()==1:return L[v][new.bit_length()-1]
        best=10**6
        w=new
        while w:
            b=w&-w;w^=b
            i=b.bit_length()-1
            if L[v][i]+new.bit_count()//2<best:
                best=min(best,L[v][i]+join(new^b))
        return best
    @lru_cache(maxsize=260000)
    def solve(A,k):
        if not A:return int(not k)
        if A.bit_count()>2*k or join(A)>k:return 0
        v=A.bit_length()-1
        val=0
        for j,sub in enumerate(flips[v],1):
            m=k-j
            if m<0:break
            sign=1 if j%2 else -1
            for tag in sub:
                B=A^tag
                if B.bit_count()>2*m:continue
                if B and B.bit_count()==2 and join(B)>m:continue
                val+=sign*solve(B,m)
        return val
    rows=[solve(3,k) for k in range(1,K+1,2)]
    print(n,R,D,K,rows,solve.cache_info().misses,flush=True)
    solve.cache_clear();join.cache_clear()
    return rows

def test(long=False):
    raw=json.loads(Path('NextShell190.json').read_bytes())
    result={}
    for n,R,top in ([(3,4,11),(2,6,15)] if long else [(2,4,11),(3,3,9),(4,2,7),(5,2,7)]):
        tab=[[1]+[0]*(top//2)]
        for r in range(1,R+1):
            z=series(n,r,top)
            delta=[a-b for a,b in zip(z,tab[-1])]
            guide=raw[str(n)]['series'][str(r)]
            assert all(v==0 for v in delta[:r]) and delta[r:r+2]==[guide[0],guide[-1]],(n,r,z,tab[-1],delta,guide)
            tab.append(z)
        result[n]=tab
    save('BallSpinLong' if long else 'BallSpin',result)
if __name__=='__main__':test('--long' in sys.argv)
