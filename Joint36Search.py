"""Adjacent-column dimers of arbitrary site separation within the two-column block.
Seek constant transverse energy on the support s_v=sign*s_u. Includes singleton spins."""
from collections import Counter
from functools import lru_cache

def certificates(w):
    n=3*w
    vertices=range(n)
    adj=[sum(1<<j for j in vertices if abs(j//3-i//3)+abs(j%3-i%3)==1) for i in vertices]
    pairs=[(i,j) for i in vertices for j in range(i,n) if j//3-i//3<=1]
    group=lambda i,j: (1<<i)|(1<<j)
    @lru_cache(None)
    def sig(i,j):
        return adj[i]^(adj[j] if i!=j else 0)
    def valid(i,j,a,b):
        return not ((sig(i,j)&group(a,b)).bit_count()%2)
    def signs(parts):
        edges=[]
        for idx,(i,j) in enumerate(parts):
            for ii in range(idx):
                u,v=parts[ii]
                terms=[(a==j and j!=i,b==v and v!=u) for a in set((i,j)) for b in set((u,v)) if adj[a]>>b&1]
                if terms: edges.append((idx,ii,terms))
        allowed=[(0,) if i==j else (0,1) for i,j in parts]
        from itertools import product
        for e in product(*allowed):
            if all(sum((-1)**((x and e[k])^(y and e[l])) for x,y in terms)==0 for k,l,terms in edges):
                yield e
    def search(left,avail,parts):
        if not left:
            for e in signs(parts): yield parts,e
            return
        dic={i:[] for i in vertices if left>>i&1}
        for i,j in avail:
            dic[i].append((i,j))
            if i!=j: dic[j].append((i,j))
        v=min(dic,key=lambda x:len(dic[x]))
        for i,j in dic[v]:
            mask=group(i,j)
            nxt=[(a,b) for a,b in avail if not (group(a,b)&mask) and valid(i,j,a,b)]
            yield from search(left^mask,nxt,parts+((i,j),))
    yield from search((1<<n)-1,pairs,())
if __name__=='__main__':
    import sys,time
    for w in range(1,int(sys.argv[1])+1):
        start=time.perf_counter()
        rows=list(certificates(w))
        print(w,len(rows),rows[:1],round(time.perf_counter()-start,3),flush=True)
