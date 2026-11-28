"""Enumerate Ising even internal subgraphs on a two-step (111) slab."""
from collections import Counter
from itertools import combinations, product

def graph_classes(lx=4, ly=3, order=6, split_boundary=False):
    n = lx * ly
    def star(i):
        x,y = divmod(i,ly)
        return (i, ((x+1)%lx)*ly+y, x*ly+(y+1)%ly)
    stars = [star(i) for i in range(n)]
    displacements = [(0,0),(1,0),(0,1)]
    def edges(layer, i, used):
        return [(layer*n+i,(layer-1)*n+stars[i][j],displacements[j]) for j in used]
    choices = list(combinations(range(3),2))
    totals = Counter()
    for k in range(order//2+1):
        for top in combinations(range(n),k):
            for pairs in product(choices, repeat=k):
                up=[e for i,pair in zip(top,pairs) for e in edges(2,i,pair)]
                parity=Counter(v for u,v,d in up)
                odd=[i for i in range(n) if parity[n+i]%2]
                budget=order-2*k-len(odd)
                if budget<0 or budget%2: continue
                for extra in combinations(range(n),budget//2):
                    counts={i: (i in odd)+2*(i in extra) for i in set(odd)|set(extra)}
                    for subsets in product(*(combinations(range(3),c) for c in counts.values())):
                        es=up+[e for i,subset in zip(counts,subsets) for e in edges(1,i,subset)]
                        odd_boundary=0
                        adj={}
                        for u,v,(dx,dy) in es:
                            if v<n:
                                odd_boundary ^= 1<<v
                                if split_boundary: v=3*n+3*(u-n)+displacements.index((dx,dy))
                            adj.setdefault(u,[]).append((v,dx,dy))
                            adj.setdefault(v,[]).append((u,-dx,-dy))
                        # Source spin signs; parity of the source cardinality is even.
                        sig=lambda s: (-1)**((s&odd_boundary).bit_count())
                        seen={}; comp=[]; winding=False
                        for seed in adj:
                            if seed in seen: continue
                            seen[seed]=(0,0); todo=[seed]; twice_edges=0
                            while todo:
                                u=todo.pop(); x,y=seen[u]; twice_edges+=len(adj[u])
                                for v,dx,dy in adj[u]:
                                    pos=x+dx,y+dy
                                    if v in seen: winding |= seen[v]!=pos
                                    else: seen[v]=pos; todo.append(v)
                            comp.append(twice_edges//2)
                        key=k,tuple(sorted(comp)),odd_boundary.bit_count(),winding
                        totals[key,'count']+=1
                        totals[key,'delta']+=sig(10)-sig(9)
    return totals

if __name__=='__main__':
    for fixed in (False,True):
        totals=graph_classes(split_boundary=fixed)
        print("Independent boundary leaves" if fixed else "Physical boundary vertices")
        for key in sorted({k for k,field in totals}):
            print(key, totals[key,'count'],totals[key,'delta'])

