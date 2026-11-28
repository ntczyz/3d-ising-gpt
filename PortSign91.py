"""Exact F2 compatibility test for a one-body edge signing on the d=2 gadget."""
from itertools import permutations,product


def families(words=False):
    d=2
    axes=range(3)
    starts=[tuple(int(i==j) for j in axes) for i in axes]
    ends=[tuple(d-int(i==j) for j in axes) for i in axes]
    edge_id={}
    def paths(a,b):
        for steps in sorted(set(permutations(sum(([i]*(b[i]-a[i]) for i in axes),[])))):
            p=a
            mask=0
            nodes={p}
            for i in steps:
                q=tuple(c+int(i==j) for j,c in enumerate(p))
                mask |= 1<<edge_id.setdefault((p,q),len(edge_id))
                nodes.add(q);p=q
            yield nodes,mask,steps
    groups={(i,j):list(paths(starts[i],ends[j])) for i in axes for j in axes}
    for pi in permutations(axes):
        parity=sum(pi[i]>pi[j] for i in axes for j in range(i+1,3))%2
        for a,b,c in product(*(groups[i,j] for i,j in enumerate(pi))):
            if a[0]&b[0] or b[0]&c[0] or a[0]&c[0]:
                continue
            yield pi,(a[2],b[2],c[2]) if words else (a[1]|b[1]|c[1]),parity


def contradiction():
    basis={}
    rows=list(families())
    for i,(_,mask,bit) in enumerate(rows):
        # Unknown overall scalar sign as well as one sign for every edge.
        row=(mask<<1)|1
        provenance=1<<i
        while row:
            pivot=row.bit_length()-1
            if pivot not in basis:
                basis[pivot]=(row,bit,provenance)
                break
            r,p,pr=basis[pivot]
            row^=r;bit^=p;provenance^=pr
        if not row and bit:
            selected=[rows[j] for j in range(i+1) if provenance>>j&1]
            return selected
    return []


if __name__=="__main__":
    from collections import Counter
    print(Counter(pi for pi,_,_ in families()))
    print(contradiction())
    names={tuple(v):w for v,w in zip(families(),families(words=True))}
    print([names[k] for k in contradiction()])
