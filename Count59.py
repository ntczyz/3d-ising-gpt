"""Count every 32-bond tree for one fixed 16-terminal interaction."""
from Prune59 import prune
from Four58 import nbr,retained,owner
from collections import Counter
from itertools import combinations
Q=((-3,0,1),(-1,-1,1),(-1,0,-2),(-1,1,2),(0,-1,-4),(0,0,0),(0,1,-3),(0,2,1),(1,-2,1),(1,-1,-2),(1,0,-5),(1,0,2),(1,1,-1),(1,2,-4),(2,0,-3),(3,0,-1))
def inventory():
    bits={v:1<<i for i,q in enumerate(Q) for v in nbr(q)}
    Z={z for v in bits for z in nbr(v) if not retained(z)}
    full=(1<<len(Q))-1
    results={}
    for z in sorted(Z):
        neighbors=[a for a in nbr(z) if a in bits]
        if len(neighbors)<2:continue
        adj={v:[a for a in nbr(v) if a in bits and a!=z] for v in bits if v!=z}
        T={v:{bits[v]:1} for v in adj}
        # A full binary branch of at most 15 vertices has height at most 7 edges.
        for _ in range(7):
            new={}
            for v,N in adj.items():
                out=Counter({bits[v]:1})
                for a,b in combinations(N,2):
                    for i,ni in T[a].items():
                        if i&bits[v]:continue
                        for j,nj in T[b].items():
                            if (i|bits[v])&j:continue
                            out[i|j|bits[v]]+=ni*nj
                new[v]=out
            if new==T:break
            T=new
        count=sum(ni*T[b].get(full^i,0) for a,b in combinations(neighbors,2) for i,ni in T[a].items())
        if count:results[z]=count
    return results
if __name__=='__main__':
    assert not prune(Q)
    trees=inventory()
    print('extra-site multiplicities',trees,'coefficient',-128*sum(trees.values()))
