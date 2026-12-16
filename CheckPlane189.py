"""Recompute path and closed forms independently, then compare with
enumerated insertions. stdlib. Optional symbolic check with --sympy.
"""
from Plane189 import A,W,axis,across,closed,series,arrays,b
from Build189 import save
from collections import defaultdict
from itertools import product
from Tiles189 import sites,outward
from pathlib import Path
import sys,json

def prefix(max_n=12):
    p={(0,0):1}
    w={((0,0),(0,0)):0}
    for n in range(1,max_n+1):
        new=defaultdict(int)
        neww=defaultdict(int)
        for a in p:
            for c in outward(a):
                new[c]+=p[a]
                for d in p:
                    if a!=d:
                        for v in outward(d):
                            neww[c,v]+=w.get((a,d),0)+2*p[a]*p[d]
        p,w=new,neww
        nodes=[(n-i,i) for i in range(n+1)]
        ring=[(n+1-i,i) for i in range(n+2)]
        for d in range(n+1):
            assert sum(w[i,j] for i,j in zip(nodes,nodes[d:]))==W(n,d)
            assert w[nodes[0],nodes[d]]==axis(n,d)
            assert w[(n-1,-1),nodes[d]]==across(n,d)
        m=n+1
        N={u:[a for a in nodes if u in outward(a)] for u in ring}
        to=set(p)
        Q=defaultdict(list)
        for i in to:
            for v in outward(i):
                for j in to:
                    if i!=j and v in outward(j):
                        for u in outward(j):
                            if u!=v:Q[u].append(i)
        for d in range(m+1):
            M=t=u=0
            for i,j in zip(ring,ring[d:]):
                for a in N[j]:
                    for c in Q[i]:
                        t+=p[c]*p[a]
                        u+=w[c,a]
                    for c in N[i]:M+=p[c]*p[a]*(len(outward(c))+len(N[i])-2)
            assert arrays(n,d)==(t,M,u if d else None),(n,d)
    return max_n

def symbol():
    from SumPlane189 import sp,h,summed
    B=(1+h)/(1-h)
    x=h/(1+h)**2
    V=1/(1-x)
    total=x**2*(8*B**4-4*B**3-4*B-4*V+2*V**2+4*V**3-16*V**4)+x*(16*B-10)+3*(1-B)
    assert sp.cancel(x**2*summed()-total)==0
    print('symbolic equal')
def run():
    if '--sympy' in sys.argv:symbol()
    n=prefix()
    sums=[closed(R) for R in range(1,129)]
    small={}
    for R,v in enumerate(sums,1):
        row=series(R)
        assert sum(row)==v
        if R<=10:small[R]=row
    other=json.loads(Path('Excess189.json').read_text())['radii']
    for R in range(1,11):
        assert small[R]==[jet[0] for jet in other[str(R)]]
    save('Plane',dict(walk_prefix_through=n,per_location=small,closed_totals=sums,
         compared_to_independent_tiles=55))
if __name__=='__main__':
    if not __debug__: raise ValueError('assertions required')
    run()
