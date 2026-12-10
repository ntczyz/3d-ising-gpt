"""Source graph polynomials for four collinear ports in a simple cubic lattice."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

LIMIT=14

def model(points,extra):
    plane=[(0,0)]+points
    edges=[]
    for j in range(len(plane)):
        for h in range(3):
            edges.append((4*j+h,4*j+h+1,2))
    for i,j in extra:
        x,y=plane[i]
        X,Y=plane[j]
        assert abs(X-x)+abs(Y-y)==1
        for h in range(4):
            edges.append((4*i+h,4*j+h, int(y!=Y)))
    return 4*len(plane),edges

def source_counts(graph):
    n,edges=graph
    adj=[[] for _ in range(n)]
    for i,(u,v,k) in enumerate(edges):
        adj[u].append((v,i));adj[v].append((u,i))
    paths={0:0}; todo=[0];tree=set()
    while todo:
        v=todo.pop()
        for w,i in adj[v]:
            if w not in paths:
                paths[w]=paths[v]^(1<<i)
                tree.add(i)
                todo.append(w)
    assert len(paths)==n
    cycles=[paths[u]^paths[v]^(1<<i) for i,(u,v,k) in enumerate(edges) if i not in tree]
    axes=[sum(1<<i for i,e in enumerate(edges) if e[2]==k) for k in range(3)]
    counts={}
    for code in (0,1,2,3,4,5,6,7):
        # The first three edges are the actual centre-column bonds.
        src=code; out=Counter()
        for it in range(1<<len(cycles)):
            if it:
                src^=cycles[(it&-it).bit_length()-1]
            if src.bit_count()<=LIMIT:
                out[tuple((src&a).bit_count() for a in axes)]+=1
        counts[code]=out
    return counts

def prod(a,b):
    out=Counter()
    for (x,y,z),p in a.items():
        for (X,Y,Z),q in b.items():
            if x+y+z+X+Y+Z<=LIMIT:
                out[(x+X,y+Y,z+Z)]+=p*q
    return out

def clean(p):return Counter({a:b for a,b in p.items() if b})

def defect(graph):
    p=source_counts(graph); d=p[0]
    delta=prod(d,p[5]); delta.subtract(prod(p[1],p[4]))
    delta.update(prod(p[3],p[6])); delta.subtract(prod(p[7],p[2]))
    d2=prod(d,d); d2[(0,0,0)]-=1
    # Formal division by D²=1+U, ord U≥4.
    ans=Counter(delta); term=Counter(delta)
    for _ in range(LIMIT//4):
        term=prod(term,d2)
        term=Counter({k:-v for k,v in term.items()})
        ans.update(term)
    return clean(delta),clean(ans)

def minus(a,b):
    v=Counter(a);v.subtract(b);return clean(v)

def result(a):
    return {' '.join(map(str,k)):v for k,v in sorted(a.items(),key=lambda q:(sum(q[0]),q[0]))}

def ambient():
    """Infinite cubic lattice through total degree 10 by local path enumeration."""
    def neighbors(u):
        for k in range(3):
            for d in (-1,1):
                yield tuple(a+d*(j==k) for j,a in enumerate(u))
    def paths(h,length):
        start=(0,0,h);end=(0,0,h+2)
        blocked={(0,0,0),(0,0,1),(0,0,2),(0,0,3)}-{start,end}
        def extend(p):
            left=length+1-len(p)
            if left==0:
                if p[-1]==end:yield tuple(p)
                return
            for q in neighbors(p[-1]):
                if q in blocked or q in p:continue
                if sum(abs(q[i]-end[i]) for i in range(3))<=left-1:
                    yield from extend(p+[q])
        return list(extend([start]))
    def step(a,b): return next(j for j in range(3) if a[j]!=b[j])
    def deg(p,q):
        z=[0,0,0]
        for u in (p,q):
            for a,b in zip(u,u[1:]):z[step(a,b)]+=1
        return z
    eight=Counter();long=Counter();chords=Counter()
    for i,j in ((4,4),(4,6),(6,4)):
        for p in paths(0,i):
            for q in paths(1,j):
                if set(p)&set(q):continue
                k=deg(p,q)
                if i+j==10:
                    long[tuple(k)]+=2;continue
                eight[tuple(k)]+=2
                edges={frozenset((a,b)) for u in (p,q) for a,b in zip(u,u[1:])}
                for a,b in combinations(p+q,2):
                    if sum(abs(a[h]-b[h]) for h in range(3))!=1:continue
                    if frozenset((a,b)) in edges:continue
                    m=k.copy();m[step(a,b)]+=2
                    chords[tuple(m)]+=2 if (a in p)==(b in p) else -2
    all10=long.copy();all10.update(chords)
    return {label:result(clean(v)) for label,v in
            [('degree8',eight),('paths10',long),('chords10',chords),('degree10',all10)]}

def main():
    dirs=[(1,0),(-1,0),(0,1),(0,-1)]
    def star(ds):return model(ds,[(0,i+1) for i in range(len(ds))])
    cases={
        'one_x':star(dirs[:1]),'two_x':star(dirs[:2]),
        'xy':star([dirs[0],dirs[2]]),'xxy':star(dirs[:3]),
        'xxyy':star(dirs),
        'square':model([(1,0),(0,1),(1,1)],[(0,1),(0,2),(1,3),(2,3)]),
        'square_cut_x':model([(1,0),(0,1),(1,1)],[(0,1),(0,2),(2,3)]),
        'square_cut_y':model([(1,0),(0,1),(1,1)],[(0,1),(0,2),(1,3)]),
    }
    vals={k:defect(g) for k,g in cases.items()}
    drops={'corner_added':('square','xy')}
    for l,(a,b) in drops.items():
        vals[l]=tuple(minus(x,y) for x,y in zip(vals[a],vals[b]))
    labels=['square','square_cut_x','square_cut_y','xy']
    join=[]
    for j in range(2):
        a,b,c,d=(vals[k][j] for k in labels)
        r=minus(minus(a,b),c);r.update(d);join.append(clean(r))
    vals['corner_both_bonds']=join
    subset_cache={}
    for sz in (3,4):
        mixed=Counter()
        for k in range(sz+1):
            for bits in combinations(range(sz),k):
                key=tuple(sorted(dirs[i] for i in bits))
                if key not in subset_cache:subset_cache[key]=defect(star(list(key)))[1]
                factor=(-1)**(sz-k)
                mixed.update({t:factor*v for t,v in subset_cache[key].items()})
        vals['mixed_%d_groups'%sz]=({},clean(mixed))
    out={k:{'Delta':result(a),'Delta_over_D2':result(b)} for k,(a,b) in vals.items()}
    out['ambient_cubic']=ambient()
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
    for k in ('xy','xxyy','corner_added','corner_both_bonds','mixed_3_groups','mixed_4_groups'):
        print(k,out[k]['Delta_over_D2'])
    print('ambient_cubic',out['ambient_cubic'])

if __name__=='__main__': main()
