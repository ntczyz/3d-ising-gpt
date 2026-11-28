"""First horizontal edge leaving the three ports of a lexicographic corner."""
from collections import Counter
import sympy as sp

t=sp.Symbol('t')
def table(edges):
    counts=Counter({(0,0):1})
    for i,j in edges:
        toggle=(1<<i)|(1<<j)
        counts+=Counter({(s^toggle,k+1):a for (s,k),a in counts.items()})
    def poly(v):
        mask=sum(1<<i for i in v)
        return sum(counts[mask,k]*t**k for k in range(len(edges)+1))
    return poly

def inspect():
    # Chips 6=O,7=X,9=Y,8=E lie over the 3x2 lower sheet.
    edges=[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]
    edges+= [(i,i+6) for i in (0,1,2,3)]+[(6,7),(6,9)]
    p=table(edges)
    z=p(())
    b=p((7,8))
    print('Z',z,'e',b)
    for name,port,after in [('OX',(6,7),(6,8)),('XY',(7,9),(8,9)),('OY',(6,9),(6,7,8,9))]:
        a=p(port);u=p(after)
        v=sp.factor(u*z-a*b)
        print(name,'old',a,'new source',u,'cov numerator',v)
        print('delta series',sp.series(t*v/(z*(z+t*b)),t,0,12))
if __name__=='__main__':inspect()
def pf_test():
    edges=[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]
    edges+= [(i,i+6) for i in (0,1,2,3)]+[(6,7),(6,9)]
    p=table(edges)
    O,X,Y,E=6,7,9,8
    pair=[p((O,X))*p((Y,E)),p((O,Y))*p((X,E)),p((O,E))*p((X,Y))]
    full=p((O,X,Y,E))*p(())
    for i,term in enumerate(pair):print('Pfaffian',i,sp.factor(full-sum(pair)+2*term))
if __name__=='__main__':pf_test()
def cycles(w,h,depth):
    from itertools import product
    bottom=[(x,y,z) for x,y,z in product(range(w),range(h),range(-depth,0))]
    O,X,Y,E=(0,0,0),(1,0,0),(0,1,0),(2,0,0)
    verts=bottom+[O,X,Y,E]
    edges=[]
    for v in verts:
        if v[2]<0:
            for d in range(3):
                q=list(v);q[d]+=1;q=tuple(q)
                if q in verts:edges.append((v,q))
    edges.extend([(O,X),(O,Y)])
    tree={verts[0]:0}
    ids=set()
    for _ in verts:
        for k,(u,v) in enumerate(edges):
            if (u in tree)!=(v in tree):
                if v in tree:u,v=v,u
                tree[v]=tree[u]^(1<<k)
                ids.add(k)
    chords=[tree[u]^tree[v]^(1<<k) for k,(u,v) in enumerate(edges) if k not in ids]
    even=[0]
    for c in chords:even.extend([m^c for m in even])
    def p(port):
        mask=0
        for v in port:mask^=tree[v]
        hist=Counter((m^mask).bit_count() for m in even)
        return sum(n*t**k for k,n in hist.items())
    terms=[p((O,X))*p((Y,E)),p((O,Y))*p((X,E)),p((O,E))*p((X,Y))]
    if depth==2:
        print("other defects",*[sp.factor(p(())*p((O,X,Y,E))-sum(terms)+2*terms[i]) for i in (0,1)])
        print("tree",[(verts.index(v),tree[v]) for v in (O,X,Y,E)],"chords",chords)
        print("edges",[(verts.index(u),verts.index(v)) for u,v in edges])
    res=sp.Poly(p(())*p((O,X,Y,E))-sum(terms)+2*terms[2],t)
    print(w,h,depth,'cycles',len(even),'first defect',min(((k[0],n) for k,n in res.terms() if n),default=None))
    return sp.factor(res.as_expr())
if __name__=='__main__':
    print(cycles(3,2,2))
    print(cycles(3,3,1))

def shortest_crossings(depth, bound=10):
    from itertools import product
    O,X,Y,E=(0,0,0),(1,0,0),(0,1,0),(2,0,0)
    v=set(product(range(3),range(2),range(-depth,0))) | {O,X,Y,E}
    def paths(a,b,block,n):
        def dfs(p):
            u=p[-1]
            if sum(abs(j-k) for j,k in zip(u,b))>n-len(p)+1:return
            if u==b:
                yield p
                return
            for q in sorted(v-set(p)-block):
                if sum(abs(j-k) for j,k in zip(u,q))!=1:continue
                if u[2]==q[2]==0 and {u,q} not in ({O,X},{O,Y}):continue
                yield from dfs(p+[q])
        return dfs([a])
    sols=[]
    for a in paths(O,E,{X,Y},bound-2):
        for b in paths(X,Y,set(a),bound+1-len(a)):
            sols.append((a,b))
    return sols
if __name__=='__main__':
    print('disjoint crossings at <=10 edges', [shortest_crossings(i) for i in (1,2)])
