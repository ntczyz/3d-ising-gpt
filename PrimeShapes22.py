"""Prime-index two-colour vertex partitions under all cubic isometries."""
from itertools import product,permutations
from collections import Counter
from functools import lru_cache
import csv
from pathlib import Path

def census(p):
    def norm(a):
        inv=pow(next(x for x in a if x%p),-1,p)
        return tuple(x*inv%p for x in a),inv
    normals={norm(a)[0] for a in product(range(p),repeat=3) if any(a)}
    @lru_cache(None)
    def images(a):
        return {norm(tuple(s*x for x,s in zip(b,sg))) for b in permutations(a) for sg in product((-1,1),repeat=3)}
    seen=set();ranks=Counter()
    for a in sorted(normals):
        if any(b<a for b,_ in images(a)):continue
        for mask in range(1,2**p-1):
            if (a,mask) in seen:continue
            residues=[i for i in range(p) if mask>>i&1]
            for b,k in images(a):
                for j in range(p):
                    seen.add((b,sum(1<<((k*i+j)%p) for i in residues)))
            # Rank of the displacement lattice in each connected quotient component.
            left=set(residues);component=[]
            while left:
                i=next(iter(left));lift={i:(0,0,0)};todo=[i];vectors=[]
                while todo:
                    u=todo.pop()
                    for d in range(3):
                        for sign in (-1,1):
                            v=(u+sign*a[d])%p
                            if v not in residues:continue
                            q=tuple(x+(sign if d==j else 0) for j,x in enumerate(lift[u]))
                            if v not in lift:lift[v]=q;todo.append(v)
                            else:
                                e=tuple(x-y for x,y in zip(q,lift[v]))
                                if any(e):vectors.append(e)
                left-=set(lift)
                rank=0
                if vectors:
                    u=vectors[0];rank=1
                    for v in vectors:
                        c=tuple(u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3] for i in range(3))
                        if any(c):
                            rank=2+int(any(sum(i*j for i,j in zip(c,w)) for w in vectors));break
                component.append(rank)
            ranks[tuple(sorted(component))]+=1
    assert len(normals)==p*p+p+1 and len(seen)==len(normals)*(2**p-2)
    return len(seen),ranks
if __name__=='__main__':
    with Path(__file__).with_name('PrimeShapes22.csv').open('w',newline='') as fh:
        out=csv.writer(fh);out.writerow(['prime','component_ranks','number_of_shapes'])
        for p in (2,3,5,7):
            n,counts=census(p)
            assert p!=2 or counts=={(0,):1,(1,):1,(2,):1}
            print(p,n,sum(counts.values()),flush=True)
            for ranks,v in sorted(counts.items()):out.writerow([p,' '.join(map(str,ranks)),v])
