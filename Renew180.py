"""Fourteen states for lexicographic admissibility, plus Hadamard products.
No pair of paths is propagated in this implementation.
"""
from collections import defaultdict
from itertools import product
from pathlib import Path
import json
R=Path(__file__).resolve().parent
zero=(0,0,0)
states=sorted([v for v in product((-1,0,1),repeat=3) if v<=zero],
              key=lambda v:(sum(map(abs,v)),v))
idx={v:i for i,v in enumerate(states)}
assert len(states)==14 and states[0]==zero
edges=[]
for v in states:
    row=[]
    for j in range(3):
        for s in ([v[j]] if v[j] else [-1,1]):
            w=v[:j]+(s,)+v[j+1:]
            if w<zero:
                row.append((j,idx[w]))
    edges.append(row)

def B(N):
    M=[[[0]*14 for i in states] for n in range(N+1)]
    for i in range(14):
        # Coordinates a,b are step counts, c is inferred from n.
        cur={(i,0,0):1}
        for n in range(N+1):
            nxt=defaultdict(int)
            for (j,a,b),p in cur.items():
                M[n][i][j]+=p*p
                for axis,k in edges[j]:
                    nxt[k,a+(axis==0),b+(axis==1)]+=p
            cur=nxt
    return M

def solve(N):
    b=B(N)
    a=[[0]*14]
    for n in range(1,N+1):
        v=[b[n][0][j]-sum(a[k][i]*b[n-k][i][j]
            for i in range(14) for k in range(1,n)) for j in range(14)]
        assert min(v)>=0
        if n>1: assert sum(v)%2==0
        a.append(v)
    return [0,0]+[sum(row)//2 for row in a[2:]],a

if __name__=='__main__':
    counts,a=solve(36)
    d=json.loads((R/'Paths180.json').read_text())['pairs_by_distance']
    assert counts[:len(d)]==d
    print('paths',counts[:14],counts[-1])
    (R/'Renew180.json').write_text(json.dumps(dict(states=states,steps=edges,counts=counts,
          first_returns=a),indent=1)+'\n')

