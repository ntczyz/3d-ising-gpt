"""First vertical coefficient via a whole two-dimensional spin layer.
Square-lattice even-subgraph enumeration by a line sweep. No use of
slab response maps, Euler tours, or any 3D coefficients.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product

def radius(p):
    return abs(p[0])+abs(p[1])
def walk(R):
    pts=sorted((i,j) for i in range(-R,R+1) for j in range(-R,R+1) if abs(i)+abs(j)<=R)
    power={p:1<<i for i,p in enumerate(pts)}
    rows=[]
    for x,y in pts:
        p=(x,y)
        choices=[[(0,0,0)],[]]
        for q in ((x+1,y),(x,y+1)):
            if q not in power:continue
            weight=1<<(6*max(radius(p),radius(q)))
            u=[(a^power[q],t+weight,c+1) for a,t,c in choices[0]]
            v=[(a^power[q],t+weight,c+1) for a,t,c in choices[1]]
            choices[1].extend(u)
            choices[0].extend(v)
        rows.append((power[p],choices))
    return rows,power
def sumgraph(rows,mask,cap):
    table={mask:Counter({0:1})}
    for bit,outs in rows:
        res=defaultdict(Counter)
        for m,poly in table.items():
            for a,t,c in outs[int(bool(m&bit))]:
                cell=res[(m&~bit)^a]
                for w,y in poly.items():
                    if (w&63)+c<=cap:
                        cell[w+t+c]+=y
        table={k:v for k,v in res.items() if v}
    assert not(set(table)-{0})
    return table.get(0,{})
def square(out,u,cap,factor=1):
    for a,k in u.items():
        for b,l in u.items():
            if (a&63)+(b&63)<=cap:
                out[a+b]+=k*l*factor
def solve(R,order):
    # numerator for the sum over all noncentral endpoints, orbit by D4
    assert R>=1 and 2*order<64
    cap=2*order
    rows,powers=walk(R)
    D=Counter()
    V=sumgraph(rows,0,cap-2)
    square(D,V,cap-2)
    assert D.pop(0)==1
    N=Counter()
    for x,y in powers:
        if x<y or y<0 or x+y==0 or x+y>order:continue
        n=sumgraph(rows,powers[(0,0)]^powers[x,y],cap-x-y)
        square(N,n,cap,4 if y==0 or x==y else 8)
    for i in range(2,cap-1,2):
        for a,v in list(N.items()):
            if v and (a&63)==i:
                for b,u in D.items():
                    if (b&63)+i<=cap:N[a+b]-=v*u
    result={():1}
    for q,k in N.items():
        if not k:continue
        digits=tuple((q>>(6*r))&63 for r in range(1,R+1))
        assert sum(digits)==q&63 and not any(d%2 for d in digits)
        word=tuple(d//2 for d in digits if d)
        assert all(digits[:len(word)])
        result[word]=k
    return result

if __name__=='__main__':
    from time import perf_counter
    start=perf_counter()
    for R,M in [(3,10),(4,8),(5,7),(6,6)]:
        u=solve(R,M)
        print(R,M,'time',round(perf_counter()-start,2),'terms',len(u),
              [u.get(i,0) for i in [(1,2,2),(2,2,1),(1,2,2,1),(2,2,2)]],flush=True)
